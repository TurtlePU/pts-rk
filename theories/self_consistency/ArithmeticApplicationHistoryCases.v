(** In three equal-length histories, either the observed endpoints form an
    application or an actual earlier row contracted the computed function
    with its computed argument. The latter supplies the three original
    digits and a strictly shorter suffix to each observed endpoint. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticParallelPassNodeView ArithmeticParallelPassEffect ArithmeticParallelPassFunctionality ArithmeticReadbackParallelNode ArithmeticReadbackParallelHistories
 ArithmeticReadbackParallelHistorySyntax ArithmeticReadbackParallelDigits ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticLambdaWorkerProfile
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticSourceModelWitnesses.
Module ArithmeticApplicationHistoryCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax ArithmeticReadbackParallelHistorySyntax.ArithmeticReadbackParallelHistorySyntax.
Local Abbreviation app:=(binary TApp).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Theorem computed G p q s n t f u z F U (M:derives G (frame p)) (L:derives G (frame q)) (N:derives G (frame s))
 (V:derives G (Eq t (app f u))) (P:derives G (actual p n t z)) (Q:derives G (actual q n f F)) (T:derives G (actual s n u U)):
 derives G (effect p F U z).
Proof.
 pose proof (ArithmeticParallelPassNodeView.node G p AppNode n f u z M (or_right _ _ _ (ArithmeticReadbackParallelNode.retarget G p n t _ z V P))) as Z.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 (radius p));[|exact Z];unfold ArithmeticQuantifierBlocks.raise;rewrite effect_rename.
 match goal with |-derives (?A::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (radius p) A);pose proof (here K A) as H end.
 pose (g:=fun i=>2+i).
 eapply (ArithmeticParallelPassEffect.transport _ (ren g p)(Var 1) _ (Var 0));[| |exact (and_right _ _ _ (and_right _ _ _ H))].
 - eapply (ArithmeticParallelPassFunctionality.observed _ (ren g p)(ren g q));
   [pose proof (m _ M) as h;rewrite frame_rename in h;exact h|pose proof (m _ L) as h;rewrite frame_rename in h;exact h|eapply and_left;exact H|apply or_right;pose proof (m _ Q) as h;rewrite actual_rename in h;exact h].
 - eapply (ArithmeticParallelPassFunctionality.observed _ (ren g p)(ren g s));
   [pose proof (m _ M) as h;rewrite frame_rename in h;exact h|pose proof (m _ N) as h;rewrite frame_rename in h;exact h|eapply and_left;eapply and_right;exact H|apply or_right;pose proof (m _ T) as h;rewrite actual_rename in h;exact h].
Qed.
Definition suffix G p n t v l H k x (T:derives G (hist (p 0)(p 5) n t v l H)) (B:derives G (Le (Succ k) l))
 (D:derives G (digit H (Succ(p 0)) k x)):derives G (pre (p 0)(p 5) n x v k).
Proof.
 pose proof (ArithmeticCallBounds.forget_successor _ _ _ B) as le.
 eapply ArithmeticLambdaWorkerProfile.trim;[eapply transitive;[exact le|eapply ArithmeticNormalHistorySyntax.length_bound;exact T]|eapply ArithmeticNormalHistorySyntax.initial;exact T|exact D|eapply ArithmeticNormalHistoryTraversal.shorten;[exact le|eapply ArithmeticNormalHistorySyntax.trace_rows;exact T]].
Qed.
Definition exposure G p q s l H I J B:=forall K g k z x y,ext G K g->
 derives K (Le (Succ k)(rn g l))->derives K (digit (rn g H)(Succ (rn g (p 0))) k z)->
 derives K (digit (rn g I)(Succ (rn g (q 0))) k x)->derives K (digit (rn g J)(Succ (rn g (s 0))) k y)->
 derives K (beta (ren g p) x y z)->derives K (rename_formula g B).
Theorem analyze G p q s n t f a v F A l H I J B
 (P:derives G (frame p)) (Q:derives G (frame q)) (R:derives G (frame s))
 (W:derives G (hist (p 0)(p 5) n t v l H)) (L:derives G (hist (q 0)(q 5) n f F l I)) (T:derives G (hist (s 0)(s 5) n a A l J))
 (E:derives G (Eq t (app f a))) (plain:derives G (Imp (Eq v (app F A)) B)) (contract:exposure G p q s l H I J B):derives G B.
Proof.
 eapply or_elim;[apply classical|apply here|].
 eapply imp_elim;[apply under;exact plain|].
 pose (o:=ArithmeticReadbackParallelDigits.slots p q s n l H I J Zero v F A v F A t f a).
 apply (ArithmeticReadbackParallelHistories.at_digit_shape _ o AppNode).
 - intros [];apply under;assumption.
 - intros [];apply under;eapply ArithmeticNormalHistorySyntax.initial;first [exact W|exact L|exact T].
 - intros K g m k old next stage ds shape steps.
   assert (mg:ext G K g) by (intros X h;exact (m _ (under _ _ _ h))).
   pose proof (mg _ P) as pp;rewrite frame_rename in pp;pose proof (mg _ Q) as qq;rewrite frame_rename in qq;pose proof (mg _ R) as rr;rewrite frame_rename in rr.
   pose proof (computed K (ren g p)(ren g q)(ren g s)(rn g n)(old whole)(old left)(old right)(next whole)(next left)(next right) pp qq rr shape (steps whole)(steps left)(steps right)) as row0.
   eapply or_elim;[exact row0|eapply and_right;apply here|apply false_elim].
   eapply imp_elim;[apply under;exact (m _ (here G (Not B)))|].
   eapply (contract _ g k (next whole)(next left)(next right));[intros X h;apply under,mg,h|apply under;exact stage|apply under;exact (ds whole)|apply under;exact (ds left)|apply under;exact (ds right)|apply here].
 - apply zero.
 - apply under;exact E.
Qed.
End ArithmeticApplicationHistoryCases.
Print Assumptions ArithmeticApplicationHistoryCases.analyze.
