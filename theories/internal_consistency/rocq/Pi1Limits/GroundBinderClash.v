(** Close the three diagram inputs in the negative case. This term consumes
    any inhabitant of the actual diagram classifier. Its stamp ceiling is fixed
    before the triple is selected. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax
 DirectRFunctionalTranslation.
From Pi1Limits Require Import GroundDegreeShape GroundDegreeMarks GroundDegreeCases GroundProofArguments
 GroundBinderDecision GroundBinderLiteral GroundOpenCode.
From Pi1Limits Require GroundDegreeDiagram GroundProofMatrix GroundDegreeWireSize.
Import DirectRKernel.Core Structural NegativeLogic Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition classifier (p:formula 3):=sentence_translation(quantify 3 p).
Definition deny p v d:=lam(classifier p)(app(shift d)(GroundProofArguments.run V0 3 v)).
Definition ceiling p c:=Nat.max c (Nat.max constants (S(stamp(classifier p)))).
Lemma lift_digits {k} (p:formula k) v:
 @lift_closed 1 (translate_formula p (@digits 0 k v))=translate_formula p(digits v).
Proof. rewrite GroundDegreeDiagram.lifted_formula. apply FunctionalTranslation.formula_ext.
 intro j;unfold digits;now rewrite lift_closed_zero. Qed.
Theorem close (p:formula 3) v d c
 (typed:Typed ε d(translate_formula(neg p)(digits v)))(cap:stamp d<=c):
 Typed ε (deny p v d)(Neg(classifier p)) /\ stamp(deny p v d)<=ceiling p c.
Proof.
 set(K:=classifier p).
 assert(formed:Typed ε K(𝓤 (level(quantify 3 p))))by(apply formation;intro i;inversion i).
 assert(fn:Typed(ε & K)V0(translate_formula(quantify 3 p)vacant)).
 { assert(eq:shift K=translate_formula(quantify 3 p)vacant).
   { rewrite <-(lift_closed_zero K),<-lift_closed_shift.
     unfold K,classifier,sentence_translation;rewrite GroundDegreeDiagram.lifted_formula.
     apply FunctionalTranslation.formula_ext;intro i;inversion i. }
   rewrite <-eq;exact(tV(ε & K)fzero). }
 pose proof(run_typed 3 p _ (ε & K) V0 v fn)as observed.
 pose proof(lift_closed_typed(ε & K)_ _ typed)as no;rewrite lift_digits in no.
 unfold deny;fold K;split.
 - apply(tLam formed). change(Typed(ε & K)(app(shift d)(run V0 3 v))(shift(@lift_closed 0 Bottom))).
   rewrite <-lift_closed_shift. eapply arrow_application;[|exact observed].
   change(Typed(ε & K)(shift d)(translate_formula(neg p)(digits v))).
   rewrite <- (lift_closed_zero d),<-lift_closed_shift;exact no.
 - cbn [stamp];unfold shift;rewrite stamp_rename.
   pose proof(run_stamp 3 (@V0 0) v (ceiling p c) (Nat.le_0_l _) ltac:(unfold ceiling;lia)).
   unfold ceiling in *;unfold K;lia.
Qed.
Theorem from_program p (full:GroundBinderDecision.program p):
 sigT (fun d:nat=>forall v,~GroundProofMatrix.truth p v ->
   {t:Term nat 0 | Typed ε t(Neg(classifier p)) /\ stamp t<=d}).
Proof.
 destruct full as[c provide];exists(ceiling p c);intros v fail.
 set(cell:=provide v);exists(deny p v (GroundBinderDecision.term cell)).
 apply close with(c:=c);[|apply paid].
 pose proof(GroundBinderDecision.typed cell)as ok.
 assert(bit cell=false)by(destruct(bit cell)eqn:b;[exfalso;apply fail,(correct cell),b|reflexivity]).
 now rewrite H in ok.
Defined.
Print Assumptions close.
Print Assumptions from_program.
