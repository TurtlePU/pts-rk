(** Apply the bounded induction hypothesis to one actual child. The Code
    and Substitute fields and the donor's operand bound pay every local. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCallBounds ArithmeticDiscreteOrder.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import Frame Geometry RawWrites History Donor Answer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.

Record ambient D P G e root:Type:=background {
 funding:derives G(frame e); assumptions:derives G(subst_formula e P); earlier:derives G(History.past D e root)
}.
Arguments funding {D P G e root} _.
Arguments assumptions {D P G e root} _.
Arguments earlier {D P G e root} _.
Record operand D G e n k u w:Type:=replacement {
 cut:derives G(Le k n); current:derives G(Donor.live D e n k u w)
}.
Arguments cut {D G e n k u w} _.
Arguments current {D G e n k u w} _.

Definition move D P G J f e d (mv:moves G J f)(a:ambient D P G e d):ambient D P J(Frame.mapped(rn f)e)(rn f d).
Proof. constructor.
 - pose proof(mv _ (funding a))as h;rewrite frame_ren in h;exact h.
 - pose proof(mv _ (assumptions a))as h;rewrite ArithmeticFormulaActions.rename_subst_formula in h;exact h.
 - pose proof(mv _ (earlier a))as h;unfold History.past in h;rewrite BoundedWalk.past_ren in h;exact h.
Qed.
Definition carry D G J f e n k u w (mv:moves G J f)(a:operand D G e n k u w):
 operand D J(Frame.mapped(rn f)e)(rn f n)(rn f k)(rn f u)(rn f w).
Proof. constructor;[exact(mv _ (cut a))|pose proof(mv _ (current a))as c;rewrite Donor.live_ren in c;exact c]. Qed.

Definition room D G e n k u w t a x (f:derives G(frame e))(arg:operand D G e n k u w)
 (src:derives G(erases(e 1)(e 2)(Succ n)t a))(full:derives G(sub(e 3)(e 4)k u t x)):
 forall j,j<6->derives G(Le(nth j[n;a;k;u;w;x]Zero)(e 0)).
Proof.
 pose(V:=transitive _ _ _ _ (get _ _ source_fit f)(get _ _ digit_fit f)).
 pose(W:=transitive _ _ _ _ (get _ _ original_fit f)(get _ _ digit_fit f)).
 pose(N:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(within _ _ _ _ _ 0 src))V).
 intros [|[|[|[|[|[|j]]]]]] guard;cbn[nth];try lia.
 - exact N.
 - exact(transitive _ _ _ _ (within _ _ _ _ _ 2 src)V).
 - exact(transitive _ _ _ _(cut arg)N).
 - exact(transitive _ _ _ _(within _ _ _ _ _ 1 full)W).
 - exact(transitive _ _ _ _(and_left _ _ _(current arg))(get _ _ digit_fit f)).
 - exact(transitive _ _ _ _(within _ _ _ _ _ 3 full)W).
Qed.
Definition call D P G e d n k u w t a x (env:ambient D P G e d)(arg:operand D G e n k u w)
 (src:derives G(erases(e 1)(e 2)(Succ n)t a))(full:derives G(sub(e 3)(e 4)k u t x))(lower:derives G(Le(Succ t)d)):
 derives G(result(e 10)(e 11)(e 12)(e 13)n k w a x).
Proof.
 pose(v:=fun j=>nth j[n;a;k;u;w;x]Zero).
 exact(History.read D G e t v (History.child D G e d t v(earlier env)lower(room _ _ _ _ _ _ _ _ _ _ (funding env)arg src full))src full(cut arg)(current arg)).
Qed.
Print Assumptions call.
