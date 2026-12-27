import Step

namespace Ward.Params
variable (w : Params)

set_option maxHeartbeats 4000000

theorem initial :
    w.step emptyRow emptyRow emptyRow w.first := by
  obtain ⟨hl, he, hd⟩ := w.L_spec
  have hx := w.hx
  have hp := w.hp
  have hr := w.hr
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₁ := w.wave_zero t ht
    have h₂ := w.wave_flip t
    have h₃ := w.near_wave w.L (t+w.P-w.x) hd
    simp only [emptyRow, first, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    simp only [emptyRow, first, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [emptyRow, first, isNext]
    grind (splits := 60) -ring only

theorem second :
    w.step emptyRow emptyRow w.first (w.green 0) := by
  obtain ⟨hl, he, hd⟩ := w.L_spec
  have hx := w.hx
  have hp := w.hp
  have hr := w.hr
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₁ := w.wave_zero t ht
    have h₂ := w.wave_flip t
    have h₃ := w.near_wave w.L (t+w.P-w.x) hd
    simp only [emptyRow, first, green, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    simp only [emptyRow, first, green, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [emptyRow, first, green, isNext]
    grind (splits := 60) -ring only

theorem third :
    w.step emptyRow w.first (w.green 0) (w.blue 0) := by
  obtain ⟨hl, he, hd⟩ := w.L_spec
  have hx := w.hx
  have hp := w.hp
  have hr := w.hr
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₁ := w.wave_zero t ht
    have h₂ := w.wave_flip t
    have h₃ := w.near_wave w.L (t+w.P-w.x) hd
    simp only [first, green, blue, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    have h₅ := w.near_wave (2*w.x) t (Nat.dvd_refl _)
    simp only [first, green, blue, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [emptyRow, first, green, blue, isNext]
    grind (splits := 60) -ring only

theorem fourth :
    w.step w.first (w.green 0) (w.blue 0) (w.red (2*w.x)) := by
  obtain ⟨hl, he, hd⟩ := w.L_spec
  have hx := w.hx
  have hp := w.hp
  have hr := w.hr
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₁ := w.wave_zero t ht
    have h₂ := w.wave_flip t
    have h₃ := w.near_wave w.L (t+w.P-w.x) hd
    simp only [green, blue, red, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    have h₅ := w.near_wave (2*w.x) t (Nat.dvd_refl _)
    simp only [green, blue, red, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [first, green, blue, red, isNext]
    grind (splits := 60) -ring only

end Ward.Params
