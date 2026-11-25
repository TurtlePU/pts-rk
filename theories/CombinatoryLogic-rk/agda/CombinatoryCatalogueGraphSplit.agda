{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCatalogueGraphSplit where

-- Structural telescope relations do not depend on product construction.
-- Only fold and remaining receive that operation, so inspecting a prefix
-- never passes an unused recursive product callback.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import StrongCombinatory as S
import CatalogueStages as St
import NominalModel as Interface
import NominalOperations as N
import NominalStageTelescope as Target
import NominalTelescopeReadout as Readout

module Relations (model : Interface.Model)
  (ConGraph : S.Con → Interface.Model.Con model → Set)
  (TyGraph : ∀ {Γ r} → S.Ty Γ r → (γ : Interface.Model.Con model)
    → ConGraph Γ γ → Interface.Model.Ty model γ r → Set)
  (extend-env : ∀ {Γ a} (A : S.Ty Γ a) (γ : Interface.Model.Con model)
    (w : ConGraph Γ γ) (T : Interface.Model.Ty model γ a) → TyGraph A γ w T
    → ConGraph (S.ext Γ A) (Interface.Model.ext model γ T)) where

  data Related {Γ : S.Con} {γ : N.Con} (w : ConGraph Γ γ)
    : ∀ {n} {rs : St.Ranks n} → S.Catalogue.Telescope Γ rs → Target.Telescope.Tel model γ rs → Set where
    done : Related w S.Catalogue.done Target.Telescope.done
    step : ∀ {n a} {rs : St.Ranks n} {A : S.Ty Γ a} {U : N.Ty γ a}
      {ts : S.Catalogue.Telescope (S.ext Γ A) rs} {us : Target.Telescope.Tel model (N.ext γ U) rs}
      (p : TyGraph A γ w U)
      → Related (extend-env {Γ} {a} A γ w U p) ts us
      → Related w (S.Catalogue.step A ts) (Target.Telescope.step U us)

  end-env : ∀ {Γ γ n} {rs : St.Ranks n} {w : ConGraph Γ γ}
    {ts : S.Catalogue.Telescope Γ rs} {us : Target.Telescope.Tel model γ rs}
    → Related w ts us → ConGraph (S.Catalogue.end ts) (Target.Telescope.end model us)
  end-env {w = w} done = w
  end-env {Γ} {γ} {w = w} (step {n} {a} {rs} {A} {U} {ts} {us} p q) =
    end-env {S.ext Γ A} {N.ext γ U} {n} {rs}
      {extend-env {Γ} {a} A γ w U p} {ts} {us} q

  prefix : ∀ {Γ γ n} {rs : St.Ranks n} {w : ConGraph Γ γ}
    {ts : S.Catalogue.Telescope Γ rs} {us : Target.Telescope.Tel model γ rs}
    → Related w ts us → (j : Fin (suc n))
    → Related w (S.Catalogue.prefix ts j) (Target.Telescope.prefix model us j)
  prefix {w = w} done j = St.fin-cases
    (λ j → Related w (S.Catalogue.prefix S.Catalogue.done j) (Target.Telescope.prefix model Target.Telescope.done j)) j done (λ ())
  prefix {Γ} {γ} {w = w} (step {n} {a} {rs} {A} {U} {ts} {us} p q) j = St.fin-cases
    (λ j → Related w (S.Catalogue.prefix (S.Catalogue.step A ts) j) (Target.Telescope.prefix model (Target.Telescope.step U us) j)) j
    done (λ k → step p (prefix {S.ext Γ A} {N.ext γ U} {n} {rs}
      {extend-env {Γ} {a} A γ w U p} {ts} {us} q k))

  domain : ∀ {Γ γ n} {rs : St.Ranks n} {w : ConGraph Γ γ}
    {ts : S.Catalogue.Telescope Γ rs} {us : Target.Telescope.Tel model γ rs}
    → Related w ts us → (j : Fin n)
    → Related w (S.Catalogue.domain-telescope ts j) (Target.Telescope.domain model us j)
  domain done ()
  domain {Γ} {γ} {w = w} (step {n} {a} {rs} {A} {U} {ts} {us} p q) j = St.fin-cases
    (λ j → Related w (S.Catalogue.domain-telescope (S.Catalogue.step A ts) j) (Target.Telescope.domain model (Target.Telescope.step U us) j)) j
    done (λ k → step p (domain {S.ext Γ A} {N.ext γ U} {n} {rs}
      {extend-env {Γ} {a} A γ w U p} {ts} {us} q k))

  domain-member : ∀ {Γ γ n} {rs : St.Ranks n} {w : ConGraph Γ γ}
    {ts : S.Catalogue.Telescope Γ rs} {us : Target.Telescope.Tel model γ rs}
    (p : Related w ts us) (j : Fin n)
    → TyGraph (S.Catalogue.domain-type ts j) (Target.Telescope.end model (Target.Telescope.domain model us j))
      (end-env (domain p j)) (Readout.Telescope.domain-type model us j)
  domain-member done ()
  domain-member {Γ} {γ} {w = w} (step {n} {a} {rs} {A} {U} {ts} {us} p q) j = St.fin-cases
    (λ j → TyGraph (S.Catalogue.domain-type (S.Catalogue.step A ts) j) (Target.Telescope.end model (Target.Telescope.domain model (Target.Telescope.step U us) j))
      (end-env (domain (step p q) j)) (Readout.Telescope.domain-type model (Target.Telescope.step U us) j)) j p (domain-member {S.ext Γ A} {N.ext γ U} {n} {rs}
        {extend-env {Γ} {a} A γ w U p} {ts} {us} q)


module Graphs (model : Interface.Model)
  (ConGraph : S.Con → Interface.Model.Con model → Set)
  (TyGraph : ∀ {Γ r} → S.Ty Γ r → (γ : Interface.Model.Con model)
    → ConGraph Γ γ → Interface.Model.Ty model γ r → Set)
  (extend-env : ∀ {Γ a} (A : S.Ty Γ a) (γ : Interface.Model.Con model)
    (w : ConGraph Γ γ) (T : Interface.Model.Ty model γ a) → TyGraph A γ w T
    → ConGraph (S.ext Γ A) (Interface.Model.ext model γ T))
  (pi-graph : ∀ {Γ a b} (A : S.Ty Γ a) (B : S.Ty (S.ext Γ A) b)
    (γ : Interface.Model.Con model) (w : ConGraph Γ γ)
    (T : Interface.Model.Ty model γ a) (p : TyGraph A γ w T)
    (U : Interface.Model.Ty model (Interface.Model.ext model γ T) b)
    → TyGraph B (Interface.Model.ext model γ T) (extend-env A γ w T p) U
    → TyGraph (S.Pi A B) γ w (Interface.Model.Pi model T U)) where

  open Relations model ConGraph TyGraph extend-env public

  fold : ∀ {Γ γ n r} {rs : St.Ranks n} {w : ConGraph Γ γ}
    {ts : S.Catalogue.Telescope Γ rs} {us : Target.Telescope.Tel model γ rs}
    (p : Related w ts us) (D : S.Ty (S.Catalogue.end ts) r) (U : N.Ty (Target.Telescope.end model us) r)
    → TyGraph D (Target.Telescope.end model us) (end-env p) U
    → TyGraph (S.Catalogue.fold ts D) γ w (Target.Telescope.fold model us U)
  fold done D U p = p
  fold {Γ} {γ} {r = r} {rs = a St.∷ rs} {w}
    (step {A = A} {U = V} {ts} {us} p q) D U h =
    pi-graph {Γ} {a} {St.product-rank rs r} A (S.Catalogue.fold ts D) γ w V p
      (Target.Telescope.fold model {N.ext γ V} {_} {r} us U)
      (fold {S.ext Γ A} {N.ext γ V} {_} {r} {rs}
        {extend-env {Γ} {a} A γ w V p} {ts} {us} q D U h)

  remaining : ∀ {Γ γ n r} {rs : St.Ranks n} {w : ConGraph Γ γ}
    {ts : S.Catalogue.Telescope Γ rs} {us : Target.Telescope.Tel model γ rs}
    (p : Related w ts us) (D : S.Ty (S.Catalogue.end ts) r) (U : N.Ty (Target.Telescope.end model us) r)
    → TyGraph D (Target.Telescope.end model us) (end-env p) U → (j : Fin (suc n))
    → TyGraph (S.Catalogue.remaining ts D j) (Target.Telescope.end model (Target.Telescope.prefix model us j))
      (end-env (prefix p j)) (Readout.Telescope.remaining model us U j)
  remaining {r = r} {w = w} done D U p j = St.fin-cases
    (λ j → TyGraph (S.Catalogue.remaining S.Catalogue.done D j) (Target.Telescope.end model (Target.Telescope.prefix model Target.Telescope.done j))
      (end-env (prefix done j)) (Readout.Telescope.remaining model Target.Telescope.done U j)) j p (λ ())
  remaining {Γ} {γ} {r = r} {w = w} (step {n} {a} {rs} {A} {U = V} {ts} {us} p q) D U h j = St.fin-cases
    (λ j → TyGraph (S.Catalogue.remaining (S.Catalogue.step A ts) D j) (Target.Telescope.end model (Target.Telescope.prefix model (Target.Telescope.step V us) j))
      (end-env (prefix (step p q) j)) (Readout.Telescope.remaining model (Target.Telescope.step V us) U j)) j
    (fold {Γ} {γ} {suc n} {r} {a St.∷ rs} {w}
      {S.Catalogue.step A ts} {Target.Telescope.step V us} (step p q) D U h)
    (remaining {S.ext Γ A} {N.ext γ V} {n} {r} {rs}
      {extend-env {Γ} {a} A γ w V p} {ts} {us} q D U h)
