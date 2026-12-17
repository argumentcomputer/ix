//! Separately selectable kernels let a compression benchmark link the current
//! hop before the next hop's fixed verifying key has been generated.
#[cfg(any(
  feature = "hop1",
  feature = "fixed-hop2",
  feature = "fixed-hop3",
  feature = "fixed-hop4",
  feature = "fixed-hop5",
  feature = "fixed-hop6",
  feature = "fixed-hop7",
  feature = "fixed-hop-final"
))]
macro_rules! generated {
  ($module:ident, $kernel:ident) => {
    #[allow(warnings, clippy::all, clippy::pedantic)]
    mod $module {
      include!(concat!(
        env!("IX_NATIVE_KERNEL_DIR"),
        "/",
        stringify!($module),
        ".rs"
      ));
    }
    pub use $module::$kernel;
  };
}

#[cfg(feature = "hop1")]
generated!(hop1, Hop1);
#[cfg(feature = "fixed-hop2")]
generated!(fixed_hop2, FixedHop2);
#[cfg(feature = "fixed-hop3")]
generated!(fixed_hop3, FixedHop3);
#[cfg(feature = "fixed-hop4")]
generated!(fixed_hop4, FixedHop4);
#[cfg(feature = "fixed-hop5")]
generated!(fixed_hop5, FixedHop5);
#[cfg(feature = "fixed-hop6")]
generated!(fixed_hop6, FixedHop6);
#[cfg(feature = "fixed-hop7")]
generated!(fixed_hop7, FixedHop7);
#[cfg(feature = "fixed-hop-final")]
generated!(fixed_hop_final, FixedHopFinal);
