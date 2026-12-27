import Step

namespace Ward.Params
variable (w : Params)

set_option maxHeartbeats 4000000

theorem capA :
    w.step (w.green (w.L-4*w.x)) (w.blue (w.L-4*w.x)) (w.red (w.L-2*w.x)) w.A := by
  obtain ⟨hl, he, hd⟩ := w.L_spec
  have hx := w.hx
  have hp := w.hp
  have hr := w.hr
  obtain ⟨hu, hv, hg⟩ := w.cuts
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₁ := w.wave_zero t ht
    have h₂ := w.wave_flip t
    have h₃ := w.near_wave w.L (t+w.P-w.x) hd
    simp only [blue, red, A, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    have h₅ := w.near_wave (w.L-2*w.x) t (Nat.dvd_sub hd (Nat.dvd_refl _))
    simp only [blue, red, A, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [green, blue, red, A, isNext]
    grind (splits := 60) -ring only

theorem capB :
    w.step (w.blue (w.L-4*w.x)) (w.red (w.L-2*w.x)) w.A w.B := by
  obtain ⟨hl, he, hd⟩ := w.L_spec
  have hx := w.hx
  have hp := w.hp
  have hr := w.hr
  obtain ⟨hu, hv, hg⟩ := w.cuts
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₁ := w.wave_zero t ht
    have h₂ := w.wave_flip t
    have h₃ := w.near_wave w.L (t+w.P-w.x) hd
    simp only [red, A, B, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    have h₅ := w.near_wave (w.L-2*w.x) t (Nat.dvd_sub hd (Nat.dvd_refl _))
    simp only [red, A, B, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [blue, red, A, B, isNext]
    grind (splits := 60) -ring only

theorem capC :
    w.step (w.red (w.L-2*w.x)) w.A w.B w.C := by
  obtain ⟨hl, he, hd⟩ := w.L_spec
  have hx := w.hx
  have hp := w.hp
  have hr := w.hr
  obtain ⟨hu, hv, hg⟩ := w.cuts
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₁ := w.wave_zero t ht
    have h₂ := w.wave_flip t
    have h₃ := w.near_wave w.L (t+w.P-w.x) hd
    simp only [A, B, C, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    have h₅ := w.near_wave (w.L-2*w.x) t (Nat.dvd_sub hd (Nat.dvd_refl _))
    simp only [A, B, C, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [red, A, B, C, fringe, isNext]
    grind (splits := 60) -ring only

theorem capD :
    w.step w.A w.B w.C w.D := by
  obtain ⟨hl, he, hd⟩ := w.L_spec
  have hx := w.hx
  have hp := w.hp
  have hr := w.hr
  obtain ⟨hu, hv, hg⟩ := w.cuts
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₁ := w.wave_zero t ht
    have h₂ := w.wave_flip t
    have h₃ := w.near_wave w.L (t+w.P-w.x) hd
    simp only [B, C, D, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    simp only [B, C, D, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [A, B, C, D, fringe, isNext]
    grind (splits := 60) -ring only

end Ward.Params
