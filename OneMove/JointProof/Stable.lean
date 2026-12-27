import Step

namespace Ward.Params
variable (w : Params)

set_option maxHeartbeats 4000000

theorem capE :
    w.step w.B w.C w.D w.E := by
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
    simp only [C, D, E, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    simp only [C, D, E, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [B, C, D, E, fringe, isNext]
    grind (splits := 60) -ring only

theorem capF :
    w.step w.C w.D w.E w.E := by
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
    simp only [D, E, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    simp only [D, E, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [C, D, E, fringe, isNext]
    grind (splits := 60) -ring only

theorem capG :
    w.step w.D w.E w.E w.E := by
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
    simp only [E, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    simp only [E, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [D, E, fringe, isNext]
    grind (splits := 60) -ring only

theorem steady :
    w.step w.E w.E w.E w.E := by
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
    simp only [E, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    simp only [E, fringe, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [E, fringe, isNext]
    grind (splits := 60) -ring only

end Ward.Params
