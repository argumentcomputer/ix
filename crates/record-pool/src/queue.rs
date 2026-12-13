use std::collections::VecDeque;
use std::sync::{Condvar, Mutex};

struct State<T> {
  priority: VecDeque<T>,
  ordinary: VecDeque<T>,
  closed: bool,
}

/// Bounded ownership transfer with ready joins ahead of claims.
pub struct WorkQueue<T> {
  capacity: usize,
  state: Mutex<State<T>>,
  changed: Condvar,
}

impl<T> WorkQueue<T> {
  pub fn new(capacity: usize) -> Self {
    assert!(capacity > 0);
    Self {
      capacity,
      state: Mutex::new(State {
        priority: VecDeque::new(),
        ordinary: VecDeque::new(),
        closed: false,
      }),
      changed: Condvar::new(),
    }
  }

  pub fn push(&self, item: T, priority: bool) -> Result<(), T> {
    let mut state = self.state.lock().unwrap();
    while !state.closed
      && state.priority.len() + state.ordinary.len() == self.capacity
    {
      state = self.changed.wait(state).unwrap();
    }
    if state.closed {
      return Err(item);
    }
    if priority {
      state.priority.push_back(item);
    } else {
      state.ordinary.push_back(item);
    }
    self.changed.notify_all();
    Ok(())
  }

  pub fn pop(&self) -> Option<T> {
    self.pop_matching(|_| true)
  }

  /// Pop the item minimizing `key` from the priority queue when non-empty,
  /// otherwise from the ordinary queue. Ties preserve FIFO arrival order.
  pub fn pop_best_by_key<K: Ord>(
    &self,
    mut key: impl FnMut(&T) -> K,
  ) -> Option<T> {
    let mut state = self.state.lock().unwrap();
    loop {
      if state.closed {
        return None;
      }
      let best_idx = |queue: &VecDeque<T>, key: &mut dyn FnMut(&T) -> K| {
        let mut best: Option<(usize, K)> = None;
        for (idx, item) in queue.iter().enumerate() {
          let k = key(item);
          if best.as_ref().is_none_or(|(_, prev)| k < *prev) {
            best = Some((idx, k));
          }
        }
        best.map(|(idx, _)| idx)
      };
      if let Some(item) = best_idx(&state.priority, &mut key)
        .and_then(|i| state.priority.remove(i))
        .or_else(|| {
          best_idx(&state.ordinary, &mut key)
            .and_then(|i| state.ordinary.remove(i))
        })
      {
        self.changed.notify_all();
        return Some(item);
      }
      state = self.changed.wait(state).unwrap();
    }
  }

  pub fn pop_matching(&self, mut accept: impl FnMut(&T) -> bool) -> Option<T> {
    let mut state = self.state.lock().unwrap();
    loop {
      if state.closed {
        return None;
      }
      if let Some(item) = state
        .priority
        .iter()
        .position(&mut accept)
        .and_then(|i| state.priority.remove(i))
        .or_else(|| {
          state
            .ordinary
            .iter()
            .position(&mut accept)
            .and_then(|i| state.ordinary.remove(i))
        })
      {
        self.changed.notify_all();
        return Some(item);
      }
      state = self.changed.wait(state).unwrap();
    }
  }

  pub fn close(&self) {
    let mut state = self.state.lock().unwrap();
    state.closed = true;
    let priority = std::mem::take(&mut state.priority);
    let ordinary = std::mem::take(&mut state.ordinary);
    self.changed.notify_all();
    drop(state);
    drop((priority, ordinary));
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use std::{
    sync::{Arc, mpsc},
    thread,
    time::Duration,
  };

  #[test]
  fn ready_joins_precede_claims_without_reordering_peers() {
    let queue = WorkQueue::new(4);
    queue.push(1, false).unwrap();
    queue.push(2, true).unwrap();
    queue.push(3, true).unwrap();
    queue.push(4, false).unwrap();
    assert_eq!(
      (queue.pop(), queue.pop(), queue.pop(), queue.pop()),
      (Some(2), Some(3), Some(1), Some(4))
    );
  }

  #[test]
  fn pop_matching_routes_items_to_compatible_lanes() {
    let queue = WorkQueue::new(4);
    queue.push((1, Some(1)), false).unwrap();
    queue.push((2, None), false).unwrap();
    queue.push((3, Some(1)), true).unwrap();
    queue.push((4, Some(0)), true).unwrap();
    assert_eq!(
      queue.pop_matching(|(_, dev)| dev.is_none() || *dev == Some(0)),
      Some((4, Some(0)))
    );
    assert_eq!(
      queue.pop_matching(|(_, dev)| dev.is_none() || *dev == Some(0)),
      Some((2, None))
    );
    assert_eq!(
      queue.pop_matching(|(_, dev)| dev.is_none() || *dev == Some(1)),
      Some((3, Some(1)))
    );
    assert_eq!(
      queue.pop_matching(|(_, dev)| dev.is_none() || *dev == Some(1)),
      Some((1, Some(1)))
    );
  }

  #[test]
  fn closing_releases_items_and_wakes_producers_and_consumers() {
    let full = Arc::new(WorkQueue::new(1));
    let stored = Arc::new(());
    full.push(Arc::clone(&stored), false).unwrap();
    let producer_queue = Arc::clone(&full);
    let (tx, rx) = mpsc::channel();
    let producer = thread::spawn(move || {
      tx.send(producer_queue.push(Arc::new(()), false).is_err()).unwrap();
    });
    full.close();
    assert_eq!(Arc::strong_count(&stored), 1);
    assert!(rx.recv_timeout(Duration::from_secs(3)).unwrap());
    producer.join().unwrap();
    assert!(full.pop().is_none());

    let empty = Arc::new(WorkQueue::<usize>::new(1));
    let consumer_queue = Arc::clone(&empty);
    let (tx, rx) = mpsc::channel();
    let consumer =
      thread::spawn(move || tx.send(consumer_queue.pop()).unwrap());
    empty.close();
    assert_eq!(rx.recv_timeout(Duration::from_secs(3)).unwrap(), None);
    consumer.join().unwrap();
  }

  #[test]
  fn pop_best_by_key_orders_within_tier_and_preserves_fifo_ties() {
    let queue = WorkQueue::new(6);
    // Priority tier: (id, rank) — rank 0 beats rank 1; ties keep FIFO order.
    queue.push((10, 1u8), true).unwrap();
    queue.push((20, 0u8), true).unwrap();
    queue.push((30, 0u8), true).unwrap();
    queue.push((40, 1u8), true).unwrap();
    // Ordinary tier: never overtakes priority tier, even with rank 0.
    queue.push((50, 0u8), false).unwrap();
    queue.push((60, 1u8), false).unwrap();
    let order: Vec<_> = (0..6)
      .map(|_| queue.pop_best_by_key(|&(_, rank)| rank).unwrap().0)
      .collect();
    assert_eq!(order, vec![20, 30, 10, 40, 50, 60]);
  }
}
