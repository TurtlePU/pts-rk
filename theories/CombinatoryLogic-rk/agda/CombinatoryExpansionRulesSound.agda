{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryExpansionRulesSound where

-- Actual interpretation of every rule in the109-rule prefix. The semantic
-- projection retained here is raw expansion typing/equality and its binding
-- operations. Unused head/readback and formation judgments map to Unit.
-- No premise assumes typing or equality of the desired conclusion.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
open import Cubical.Data.Unit using (Unit; tt)
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryExpansionEquality as Eq
import CombinatoryExpansionRules as Rules
import CombinatoryHeadRules as Heads
import CombinatoryEqualityRules as Earlier
import ChurchRuleSemantics as Model
open import CombinatoryImageRules using (lookup)
open import CombinatoryRawExpansionData
open import CombinatoryRawExpansionSemantics

method0 : Model.Action Semantic (lookup Rules.new-schemas fzero)
method0 σ ps = refl

method1 : Model.Action Semantic (lookup Rules.new-schemas (fsuc fzero))
method1 σ ps = refl

method2 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc fzero)))
method2 σ ps = cong suc (ps fzero)

method3 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc fzero))))
method3 σ ps = refl

method4 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc fzero)))))
method4 σ ps = cong free (ps fzero)

method5 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
method5 σ ps = cong₂ application (ps fzero) (ps (fsuc fzero))

method6 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
method6 σ ps = cong₂ function (ps fzero) (ps (fsuc fzero))

method7 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
method7 σ ps = cong₂ product (ps fzero) (ps (fsuc fzero))

method8 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
method8 σ ps = refl

method9 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
method9 σ ps = refl

method10 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
method10 σ ps = refl

method11 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
method11 σ ps = cong (rename suc) (ps fzero) ∙ (ps (fsuc fzero))

method12 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
method12 σ ps = refl

method13 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
method13 σ ps = (ps fzero)

method14 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
method14 σ ps = refl

method15 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
method15 σ ps = (ps fzero)

method16 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
method16 σ ps = cong₂ application (ps fzero) (ps (fsuc fzero))

method17 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
method17 σ ps = cong₂ function (ps fzero) (ps (fsuc fzero))

method18 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
method18 σ ps = cong₂ product (ps fzero) (ps (fsuc fzero))

method19 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))
method19 σ ps = λ Γ ν h → subst (E.Typing Γ (ν zero))
  (sym (read-renaming ν suc (decode (σ (fsuc fzero)))) ∙ cong (read ν) (ps fzero)) (fst h)

method20 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))
method20 σ ps = λ Γ ν h → subst (E.Typing Γ (ν (suc (number (σ (fsuc (fsuc fzero))))) ))
  (sym (read-renaming ν suc (decode (σ (fsuc (fsuc (fsuc fzero)))))) ∙ cong (read ν) (ps (fsuc fzero)))
  ((ps fzero) Γ (λ i → ν (suc i)) (snd h))

method21 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))
method21 σ ps = λ ν → subst (E.Equal (R.app (R.lam (expand ν (σ fzero)) (expand (lift ν) (σ (fsuc fzero)))) (expand ν (σ (fsuc (fsuc fzero))))))
  (sym (read-single ν (decode (σ (fsuc fzero))) (decode (σ (fsuc (fsuc fzero))))) ∙ cong (read ν) (ps fzero)) (E.step R.beta)

method22 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))
method22 σ ps = λ ν → Eq.application ((ps fzero) ν) E.reflexivity

method23 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))
method23 σ ps = λ ν → Eq.application E.reflexivity ((ps fzero) ν)

method24 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))
method24 σ ps = λ ν → Eq.function ((ps fzero) ν) E.reflexivity

method25 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))
method25 σ ps = λ ν → Eq.function E.reflexivity ((ps fzero) (lift ν))

method26 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))
method26 σ ps = λ ν → Eq.product ((ps fzero) ν) E.reflexivity

method27 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))
method27 σ ps = λ ν → Eq.product E.reflexivity ((ps fzero) (lift ν))

method28 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))
method28 σ ps = λ ν → E.reflexivity

method29 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))
method29 σ ps = (ps fzero)

method30 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))
method30 σ ps = λ ν → E.symmetry ((ps fzero) ν)

method31 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))
method31 σ ps = λ ν → E.transitivity ((ps fzero) ν) ((ps (fsuc fzero)) ν)

method32 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))
method32 σ ps = λ Γ ν h → E.universe (number (σ (fsuc fzero)))

method33 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))
method33 σ ps = λ Γ ν h → subst (E.Typing Γ (R.pi (expand ν (σ (fsuc fzero))) (expand (lift ν) (σ (fsuc (fsuc fzero))))))
  (cong R.U (ps (fsuc (fsuc fzero)))) (E.product ((ps fzero) Γ ν h)
    ((ps (fsuc fzero)) (E.extend Γ (expand ν (σ (fsuc fzero)))) (lift ν) (extend-valid ν (σ fzero) (σ (fsuc fzero)) h)))

method34 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))
method34 σ ps = (ps fzero)

method35 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))
method35 σ ps = λ Γ ν h → E.function ((ps fzero) Γ ν h)
  ((ps (fsuc fzero)) (E.extend Γ (expand ν (σ (fsuc fzero)))) (lift ν) (extend-valid ν (σ fzero) (σ (fsuc fzero)) h))

method36 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))
method36 σ ps = λ Γ ν h → subst (E.Typing Γ (R.app (expand ν (σ (fsuc fzero))) (expand ν (σ (fsuc (fsuc fzero))))))
  (sym (read-single ν (decode (σ (fsuc (fsuc (fsuc (fsuc fzero)))))) (decode (σ (fsuc (fsuc fzero))))) ∙ cong (read ν) (ps (fsuc (fsuc fzero))))
  (E.application ((ps fzero) Γ ν h) ((ps (fsuc fzero)) Γ ν h))

method37 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))
method37 σ ps = λ Γ ν h → E.conversion ((ps fzero) Γ ν h) ((ps (fsuc fzero)) Γ ν h) ((ps (fsuc (fsuc fzero))) ν)

method38 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))
method38 σ ps = E.empty

method39 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))
method39 σ ps = E.extend (ps fzero) ((ps (fsuc fzero)) (snd (frame (σ fzero))) (canonical (fst (frame (σ fzero)))) (valid-frame (σ fzero)))

method40 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))
method40 σ ps = λ Γ ν h → tt

method41 : Model.Action Semantic (lookup Rules.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))
method41 σ ps = λ Γ ν h →
  subst (E.Typing Γ (expand ν (σ (fsuc (fsuc (fsuc (fsuc fzero)))))))
    (sym (cong (read ν) (ps (fsuc fzero))) ∙ read-replacement ν (tuple (σ (fsuc (fsuc fzero)))) (decode (σ (fsuc (fsuc (fsuc fzero))))))
    ((ps (fsuc (fsuc fzero))) Γ ν h)
  , (ps fzero) Γ ν h

expansion-methods : Model.Methods Semantic Rules.new-schemas
expansion-methods = method0 , method1 , method2 , method3 , method4 , method5 , method6 , method7 , method8 , method9 , method10 , method11 , method12 , method13 , method14 , method15 , method16 , method17 , method18 , method19 , method20 , method21 , method22 , method23 , method24 , method25 , method26 , method27 , method28 , method29 , method30 , method31 , method32 , method33 , method34 , method35 , method36 , method37 , method38 , method39 , method40 , method41 , tt

earlier-methods : Model.Methods Semantic Earlier.schemas
earlier-methods = (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , tt

head-methods : Model.Methods Semantic Heads.new-schemas
head-methods = (λ σ ps → refl) , (λ σ ps → refl) , (λ σ ps → cong suc (ps fzero)) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , tt

model : Model.Model Semantic Rules.rules
model = Model.from-methods {P = Semantic} {rs = Rules.schemas} (Model.append {P = Semantic} {rs = Heads.schemas} {ss = Rules.new-schemas} (Model.append {P = Semantic} {rs = Earlier.schemas} {ss = Heads.new-schemas} earlier-methods head-methods) expansion-methods)
