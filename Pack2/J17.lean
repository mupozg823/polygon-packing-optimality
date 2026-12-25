import Pack2.J14
/-! 덮개 조각을 자리로도 나눈다 -/
namespace Packing.J
theorem Sl.sx {R D per X0 X1 X2 Y0 Y1 a b} (h : Sl R D per X0 X1 Y0 Y1 a b) (h' : Sl R D per X1 X2 Y0 Y1 a b) : Sl R D per X0 X2 Y0 Y1 a b := fun x y θ hv h1 h2 h3 h4 h5 h6 => by
  rcases le_total (x*2^40) (X1:ℝ) with g | g
  exacts [h x y θ hv h1 g h3 h4 h5 h6, h' x y θ hv g h2 h3 h4 h5 h6]
theorem Sl.sy {R D per X0 X1 Y0 Y1 Y2 a b} (h : Sl R D per X0 X1 Y0 Y1 a b) (h' : Sl R D per X0 X1 Y1 Y2 a b) : Sl R D per X0 X1 Y0 Y2 a b := fun x y θ hv h1 h2 h3 h4 h5 h6 => by
  rcases le_total (y*2^40) (Y1:ℝ) with g | g
  exacts [h x y θ hv h1 h2 h3 g h5 h6, h' x y θ hv h1 h2 g h4 h5 h6]
end Packing.J
