(** The terms occurring in an actual history ending in a sort form a bounded
    predicate closed under a further pass in any other valid finite table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticLambdaWorkerProfile ArithmeticParallelPassObservation ArithmeticParallelPassFunctionality ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticParallelHistoryMembership.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticParallelHistoryInvariantSyntax.ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant.ArithmeticParallelHistoryInvariant.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation shifted:=ArithmeticParallelPassObservation.ren.
Local Abbreviation pass:=ArithmeticParallelPassObservation.actual.
Definition occurs L M l x:=check (Member L M l) x.
Definition put G L M l i x (I:derives G (Le i l)) (D:derives G (digitF L (Succ M) i x)):derives G (occurs L M l x).
Proof. apply (ex_intro _ _ i);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite bounded_digit_subst;cbn [subst_term];rewrite !instantiate_shift_term;apply and_intro;assumption. Defined.
Definition at_member G L M l x B (O:derives G (occurs L M l x))
 (go:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall i,
 derives K (Le i (rename_term f l))->derives K (digitF (rename_term f L) (Succ (rename_term f M)) i (rename_term f x))->derives K (rename_formula f B)):derives G B.
Proof. eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1 l);[|exact O];unfold ArithmeticQuantifierBlocks.raise;
 eapply (go _ (fun j=>1+j) (ArithmeticFusedZeroFrameWitnesses.raised 1 l G _) (Var 0));[apply under,here|apply here]. Defined.
Definition pinned_step G p n u v a (M:derives G (frm p)) (A:derives G (pass p n u v)) (F:derives G (Eq u (unary TSort a))):derives G (Eq v (unary TSort a)).
Proof.
 apply symmetry;eapply (ArithmeticParallelPassFunctionality.sort_fixed G p n a);[exact M|].
 eapply ArithmeticFactTransport.transport;[|exact A];split;[apply eq_reflexivity|split;[exact F|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition config_at p n L l b A:=Config (p 0) (p 5) n L l (unary TSort b) A.
Definition chain p n x b l L:=ArithmeticNormalHistorySyntax.history (p 0) (p 5) n x (unary TSort b) l L.
Lemma chain_rename p n x b l L f:rename_formula f (chain p n x b l L)=chain (shifted f p) (rename_term f n) (rename_term f x) (rename_term f b) (rename_term f l) (rename_term f L).
Proof. unfold chain;rewrite ArithmeticNormalHistorySyntax.history_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma occurs_rename L M l x f:rename_formula f (occurs L M l x)=occurs (rename_term f L) (rename_term f M) (rename_term f l) (rename_term f x).
Proof. apply check_rename. Qed.
Definition nonzero G p q n x b l L i a u v (M:derives G (frm p)) (N:derives G (frm q))
 (H:derives G (chain q n x b l L)) (P:derives G (pass p n u v))
 (I:derives G (Le i l)) (D:derives G (digitF L (Succ (q 0)) i u)) (E:derives G (Eq i (Succ a))):derives G (occurs L (q 0) l v).
Proof.
 pose proof (left_equality G i (Succ a) l E I) as room.
 pose proof (ArithmeticNormalHistoryTraversal.digit_index G L (Succ (q 0)) i (Succ a) u E D) as d.
 eapply (open_previous G (config_at q n L l b (Pinned b)) a u);
 [exact room|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ H)|exact d|].
 intros K f m z Z A;rewrite occurs_rename.
 pose proof (m _ M) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm;pose proof (m _ N) as nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
 pose proof (m _ P) as pp;rewrite ArithmeticParallelPassObservation.actual_rename in pp.
 pose proof (m _ room) as j;cbn [rename_formula rename_term] in j.
 pose proof (ArithmeticParallelPassFunctionality.agree K (shifted f q) (shifted f p) (rename_term f n) (rename_term f u) z (rename_term f v) nn mm A pp) as eqv.
 eapply (put K _ _ _ (rename_term f a));[apply ArithmeticCallBounds.forget_successor;exact j|eapply ArithmeticLambdaWorkerProfile.digit_value;[exact eqv|exact Z]].
Defined.
Definition member_step G p q n x b l L i u v (M:derives G (frm p)) (N:derives G (frm q))
 (H:derives G (chain q n x b l L)) (P:derives G (pass p n u v))
 (I:derives G (Le i l)) (D:derives G (digitF L (Succ (q 0)) i u)):derives G (occurs L (q 0) l v).
Proof.
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G i)| |].
 - pose proof (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ H) as F.
   pose proof (ArithmeticNormalHistoryTraversal.finish _ _ L i u (unary TSort b) (here _ _) (under _ _ _ D) (under _ _ _ F)) as U.
   eapply (put _ L (q 0) l Zero v);[apply ArithmeticOrderDeductions.zero|].
   eapply ArithmeticLambdaWorkerProfile.digit_value;[apply symmetry;eapply pinned_step;[apply under;exact M|apply under;exact P|exact U]|apply under;exact F].
 - eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1 i);[|apply here];unfold ArithmeticQuantifierBlocks.raise;rewrite occurs_rename.
   match goal with |-derives ?K _=>let g:=constr:(fun j=>1+j) in
   assert (move:ArithmeticFusedZeroFrameWitnesses.move G K g) by (intros X A;apply ArithmeticFusedZeroFrameWitnesses.raised,under;exact A) end.
   pose proof (move _ M) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm;pose proof (move _ N) as nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
   pose proof (move _ H) as h;rewrite chain_rename in h;pose proof (move _ P) as pass0;rewrite ArithmeticParallelPassObservation.actual_rename in pass0.
   pose proof (move _ D) as d;rewrite bounded_digit_rename in d.
   eapply (nonzero _ (shifted S p) (shifted S q));[exact mm|exact nn|exact h|exact pass0|exact (move _ I)|exact d|apply here].
Defined.
Definition member_closed G p q n x b l L u v (M:derives G (frm p)) (N:derives G (frm q))
 (H:derives G (chain q n x b l L)) (P:derives G (pass p n u v)) (O:derives G (occurs L (q 0) l u)):derives G (occurs L (q 0) l v).
Proof.
 eapply at_member;[exact O|];intros K f m i j d;rewrite occurs_rename.
 pose proof (m _ M) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm;pose proof (m _ N) as nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
 pose proof (m _ H) as h;rewrite chain_rename in h;pose proof (m _ P) as pp;rewrite ArithmeticParallelPassObservation.actual_rename in pp.
 eapply (member_step K (shifted f p) (shifted f q));[exact mm|exact nn|exact h|exact pp|exact j|exact d].
Defined.
End ArithmeticParallelHistoryMembership.
Print Assumptions ArithmeticParallelHistoryMembership.member_closed.
