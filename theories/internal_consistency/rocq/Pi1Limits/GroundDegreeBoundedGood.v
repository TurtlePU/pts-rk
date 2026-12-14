(** Direct use of the Good variable at its actual rank-ten motive. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Reduction AbstractRewriting Preservation.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFunctionalBounded DirectRFunctionalCases.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeBoundedRealizer GroundDegreeBoundedFold.
Import ListNotations Codes DirectRKernel.Core Structural NegativeLogic FunctionalCases.
Unset Implicit Arguments.

Lemma source_form {k}(G:Ctx nat k)x g q:
 @wf nat RankSorts k G->Typed G x(lift_closed Domain)->Typed G g(GoodAt x)->
 Typed G q(Arrow(lift_closed Domain)(𝓤 10))->Typed G(app g q)(induction_result q x).
Proof.
 intros ctx tx tg tq.
 pose proof(lift_closed_typed G _ _ specialize_typed)as H.
 change(Typed G(lift_closed specialize)(Π(lift_closed Domain)(Π(GoodAt V0)
     (Π(Arrow(lift_closed Domain)(𝓤 10))(induction_result V0(shift(shift V0)))))))in H.
 unfold induction_result,step_type,binary_type,FunctionalBounded.successor_at in H.
 Foundations.feed_object H tx. Foundations.feed_object H tg. Foundations.feed_object H tq.
 eapply(subject_reduction' _ _ _ H ctx).
 change (app(app(app (lam(lift_closed Domain)(lam(GoodAt V0)
   (lam(Arrow(lift_closed Domain)(𝓤 10))(app(shift V0)V0)) ))x)g)q ↠ᵝ app g q).
 eapply rtc_step;[apply step_app_left,step_app_left,step_beta|].
 eapply rtc_step;[apply step_app_left,step_beta|].
 eapply rtc_step;[apply step_beta|].
 cbn [subst replace transpose fin_match V0 shift rename weak].
 change(app(subst(shift g)q)q ↠ᵝ app g q);rewrite substitute_shift;reflexivity.
Qed.
Definition body n (x:expr) h:=spine [closed(FunctionalBounded.invariant_motive n);initial n;step n;combine n false;combine n true]h.
Theorem run {k}(G:Ctx nat k)env n x h:
 @wf nat RankSorts k G->Typed G(scoped env x)(lift_closed Domain)->Typed G(scoped env h)(GoodAt(scoped env x))->
 Typed G(scoped env(body n x h))(InvariantAt n(scoped env x)).
Proof.
 intros ctx tx tg;pose proof(source_form G _ _ _ ctx tx tg(motive_in_context G n))as hd.
 apply(start _ n _ _ tx).
 exact(arrow_application _ _ _ _ _ (arrow_application _ _ _ _ _ (arrow_application _ _ _ _ _
 (arrow_application _ _ _ _ _ hd (GroundDegreeBoundedFold.zero G env n))(successor_field G env n))(binary_field G env n false))(binary_field G env n true)).
Qed.
Print Assumptions run.
