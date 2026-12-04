(** A single original binder supplies the cut prefix used by the borrowed request. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase CutBinder CutAppDescent CutCodomain CutBranches.
From ManuscriptFundedBinders Require Descent.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Borrow.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext := (binary GExtend).
Local Abbreviation row e op xs := (fact (e 6) (Succ(e 5)) op xs).

Definition base (e:env) := CutAppBase.base e.
Definition initial e := CutBinder.fresh_tape e(CutSpine.cut_base e).
Definition next e dd t AC C := CutAppDescent.below(base e)dd(e 15)t AC C.
Definition tape e dd t AC C := CutAppDescent.next_tape e(base e)(initial e)dd(e 15)t AC C.

Theorem layout G e n dd t AC C
 (geo:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (ddfit:derives G(Le dd(e 1)))(oldfit:derives G(Le(ext(ext(e 13)(e 14))AC)(e 1)))
 (d0:derives G(row e Natural[e 12;n]))(d1:derives G(row e Natural[e 15;Succ n]))
 (d2:derives G(row e Natural[dd;Succ(Succ n)]))
 (domain:derives G(row e Substitute[Zero;e 16;AC;C]))
 (shifted:derives G(row e Shift[Zero;e 16;t]))
 (ctx:derives G(row e Context[Succ n;ext(e 13)C]))
 (ns:derives G(Le(Succ n)(e 7)))(nf:derives G(Le n(e 7)))
 (cf:derives G(Le(ext(e 13)C)(e 7)))(tf:derives G(Le t(e 7))):
 derives G(Frame.layout true e(next e dd t AC C)(tape e dd t AC C)
   (cj dd(ext(ext(e 13)(e 14))AC))(cj(e 15)(ext(e 13)C))(CutCodomain.context e)).
Proof.
 pose(root:=and_left _ _ _ geo).
 assert(fields:forall i,i<5->derives G(Le(base e i)(e 7))).
 { intros i hi;pose(b:=CutAppBase.field G e(base e)i hi root).
   clearbody b;destruct (Nat.ltb i 2);[eapply transitive;[exact b|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo))))) ]|exact b]. }
 assert(history:derives G(CutFrames.traces true e(base e)(initial e)(CutCodomain.context e))).
 { apply and_intro;[apply eq_reflexivity|].
   exact(CutSpine.begin_path G true e _ (CutAppDescent.tip_paid G e(base e) fields)). }
 apply and_intro;[apply and_intro|exact(Frame.validate _ _ _ _ _ d1 ctx)].
 - exact(Descent.descend G true e(base e)(initial e)(CutCodomain.context e)(Succ n)n dd(e 15)t AC C
   geo setup history ddfit oldfit d1 d0 d2 d1 domain shifted ns nf(fields 0 ltac:(lia))cf tf).
 - apply or_left,and_intro;apply eq_reflexivity.
Qed.
Print Assumptions layout.
