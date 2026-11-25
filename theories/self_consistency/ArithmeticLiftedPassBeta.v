(** The actual copy chosen by a ranked contraction supplies its lifted
    edge, using only the preallocated graphs and two matching child edges. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFormulaActions ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticCallBounds ArithmeticStampCopyProgram ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticUniformStampObservers ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformSweepProvenance ArithmeticUniformContractumSupply ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassStorage ArithmeticLiftedCopyBridge ArithmeticLiftedPassRows.
Module ArithmeticLiftedPassBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLiftedPassProgram.ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors.ArithmeticLiftedPassConstructors ArithmeticLiftedPassRows.ArithmeticLiftedPassRows.
Local Abbreviation fs:=(nat->term).
Local Abbreviation cp:=ArithmeticStampCopyProgram.copied.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation box:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation bound:=ArithmeticLiftedPassStorage.bound.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Local Abbreviation original:=ArithmeticUniformSweepNodeFrame.original.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Definition coordinates (s r:fs) l i:=nth i [s 1;s 2;s 3;s 4;s 5;s 10;Zero;r 2;r 6;Zero;r 7;r 3;r 9;l;s 6;r 14;r 10;r 11] Zero.
Definition switch G R T U W body arg u (E:derives G (Eq R T)) (F:derives G (Eq U W)) (O:derives G (raw R (Succ U) Substitute [Zero;arg;body;u])):derives G (raw T (Succ W) Substitute [Zero;arg;body;u]).
Proof.
 pose proof (eq_subst G R T (raw (Var 0) (Succ(shift_term U)) Substitute [Zero;shift_term arg;shift_term body;shift_term u])) as a;unfold inst in a;rewrite !ArithmeticCheckerFacts.fact_subst in a;cbn [map subst_term] in a;rewrite !instantiate_shift_term in a.
 pose proof (eq_subst G U W (raw (shift_term T) (Succ(Var 0)) Substitute [Zero;shift_term arg;shift_term body;shift_term u])) as b;unfold inst in b;rewrite !ArithmeticCheckerFacts.fact_subst in b;cbn [map subst_term] in b;rewrite !instantiate_shift_term in b;exact (b F (a E O)).
Defined.
Local Abbreviation lb:=ArithmeticRankedCompactRows.left_small.
Local Abbreviation rb:=ArithmeticRankedCompactRows.right_small.
Definition bind_room G W g c l r (B:derives G (Le (bind g c l r) W)):derives G (And (Le g W) (And (Le c W) (And (Le l W) (Le r W)))).
Proof. repeat apply and_intro;[eapply transitive;[apply lb|eapply transitive;[apply lb|exact B]]|eapply transitive;[apply rb|eapply transitive;[apply lb|exact B]]|eapply transitive;[apply lb|eapply transitive;[apply rb|exact B]]|eapply transitive;[apply rb|eapply transitive;[apply rb|exact B]]]. Defined.
Definition left_label G p n t l an bod x g c a b (E:derives G (Eq x (bind g c a b))) (F:derives G (edge p n t l (lam an bod) x)):derives G (edge p n t l (lam an bod) (bind g c a b)).
Proof. eapply ArithmeticFactTransport.transport;[|exact F];repeat first [split|apply eq_reflexivity|exact E|exact tt]. Defined.
Theorem install_beta G p q old s d r P C l h (M:derives G (ready p q)) (D:derives G (edges q old s r)) (F:frame G p old s d r P) (Z:derives G (cert (worker p s r d) C l h)) (N:derives G (post p s r d l h)) (S:derives G (original p (ArithmeticRankedRedexProgram.Application old) s))
 (LF:derives G (edge p (s 1) (s 2) (s 4) (lam (r 2) (r 3)) (r 4))) (R:derives G (edge p (s 1) (s 3) (s 5) (r 6) (r 7))):
 derives G (edge p (s 1) (ArithmeticUniformSweepBetaSource.app s) (ArithmeticUniformSweepBetaSource.label s) (r 9) l).
Proof.
 pose (w:=coordinates s r l);pose proof (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F) as fn;pose proof (left_label _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ fn) LF) as L.
 pose proof (bind_room _ _ _ _ _ _ (field _ _ _ _ _ _ _ 4 L)) as bd. pose proof (and_left _ _ _ N) as target.
 pose proof (ArithmeticLiftedCopyBridge.fixed G p q old s d r P C l h M D F Z) as copied0;pose proof (ArithmeticLiftedCopyBridge.raw_equations G p q old s r M D) as eqs.
 assert (copyrow:derives G (proxy_at (box p) w)).
 { eapply proxy_row;[do 3 eapply and_right;exact M|exact copied0|eapply transitive;[apply reflects;eapply and_left;exact copied0|apply ArithmeticDigitBounds.extend_left]]. }
 eapply (install G (box p) Beta w (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)))).
 - intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]]] _.
   + exact (field _ _ _ _ _ _ _ 0 L).
   + exact (field _ _ _ _ _ _ _ 1 L).
   + exact (field _ _ _ _ _ _ _ 1 R).
   + exact (field _ _ _ _ _ _ _ 2 L).
   + exact (field _ _ _ _ _ _ _ 2 R).
   + exact (rf _ _ _ _ _ _ _ _ 4 S).
   + apply zero.
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact (field _ _ _ _ _ _ _ 3 L)].
   + exact (field _ _ _ _ _ _ _ 3 R).
   + apply zero.
   + exact (field _ _ _ _ _ _ _ 4 R).
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact (field _ _ _ _ _ _ _ 3 L)].
   + exact (rf _ _ _ _ _ _ _ _ 2 target).
   + exact (rf _ _ _ _ _ _ _ _ 3 target).
   + eapply and_left;exact bd.
   + eapply and_left;eapply and_right;exact bd.
   + eapply and_left;do 2 eapply and_right;exact bd.
   + do 3 eapply and_right;exact bd.
   + destruct i;apply zero.
 - exact (headroom _ _ _ _ _ _ _ _ _ _ _ _ S target).
 - apply and_intro;[exact L|apply and_intro;[exact R|exact copyrow]].
 - eapply switch;[eapply and_right;exact eqs|eapply and_left;exact eqs|exact (ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ F)].
Qed.
End ArithmeticLiftedPassBeta.
Print Assumptions ArithmeticLiftedPassBeta.install_beta.
