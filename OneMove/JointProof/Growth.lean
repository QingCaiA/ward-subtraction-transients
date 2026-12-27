import Step

namespace Ward.Params
variable (w : Params)

set_option maxHeartbeats 4000000

theorem growGreen (m : Nat) (hm : 2*w.x ≤ m) (hM : m+4*w.x ≤ w.L)
    (hdm : 2*w.x ∣ m) :
    w.step (w.green (m-2*w.x)) (w.blue (m-2*w.x)) (w.red m) (w.green m) := by
  obtain ⟨hl, he, hd⟩ := w.L_spec
  have hx := w.hx
  have hp := w.hp
  have hr := w.hr
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₁ := w.wave_zero t ht
    have h₂ := w.wave_flip t
    have h₃ := w.near_wave w.L (t+w.P-w.x) hd
    simp only [blue, red, green, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    have h₅ := w.near_wave m t hdm
    have h₆ := w.near_wave (m+2*w.x) t (Nat.dvd_add hdm (Nat.dvd_refl _))
    simp only [blue, red, green, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [green, blue, red, isNext]
    grind (splits := 60) -ring only

theorem growBlue (m : Nat) (hm : 2*w.x ≤ m) (hM : m+4*w.x ≤ w.L)
    (hdm : 2*w.x ∣ m) :
    w.step (w.blue (m-2*w.x)) (w.red m) (w.green m) (w.blue m) := by
  obtain ⟨hl, he, hd⟩ := w.L_spec
  have hx := w.hx
  have hp := w.hp
  have hr := w.hr
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₁ := w.wave_zero t ht
    have h₂ := w.wave_flip t
    have h₃ := w.near_wave w.L (t+w.P-w.x) hd
    simp only [red, green, blue, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip t
    have h₂ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₂
    have h₃ := w.near_wave w.L t hd
    have h₄ := w.near_wave 0 t (by simp)
    have h₅ := w.near_wave m t hdm
    have h₆ := w.near_wave (m+2*w.x) t (Nat.dvd_add hdm (Nat.dvd_refl _))
    simp only [red, green, blue, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [blue, red, green, isNext]
    grind (splits := 60) -ring only

theorem growRed (m : Nat) (hm : 2*w.x ≤ m) (hM : m+4*w.x ≤ w.L)
    (hdm : 2*w.x ∣ m) :
    w.step (w.red m) (w.green m) (w.blue m) (w.red (m+2*w.x)) := by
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
    have h₅ := w.near_wave m t hdm
    have h₆ := w.near_wave (m+2*w.x) t (Nat.dvd_add hdm (Nat.dvd_refl _))
    simp only [green, blue, red, isNext]
    grind (splits := 60) -ring only
  · intro t ht hb
    have h₁ := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega] at h₁
    have h₂ := w.near_wave w.L t hd
    have h₃ := w.wave_zero (t+w.x-w.P) (by omega)
    simp only [red, green, blue, isNext]
    grind (splits := 60) -ring only

end Ward.Params
