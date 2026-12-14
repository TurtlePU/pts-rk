(** The output and the universally requested classifier of the source lift.
    Source and six-rule tables share the full term and the label wires. *)
From ManuscriptSourceSix Require Export SignedGraft.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticDecoration Require Import Storage TagPackets.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition cap (e:nat->term) V:=Add(ceiling(e 0))V.
Definition payload e V H L K n D E c T g:=ArithmeticBoundedQuantifierBlocks.exists_block 3(cap e V)
 (PhysicalConversion.point(act(up 3)e)(up 3 n)(up 3 c)(Var 2)(Var 1)(up 3 V)(up 3 H)(up 3 L)(up 3 K)
 (up 3 D)(up 3 E)(Var 0)(up 3 T)(up 3 g)).
Lemma point_sub e n c x h V H L K D E p T g s:subst_formula s(PhysicalConversion.point e n c x h V H L K D E p T g)=
 PhysicalConversion.point(act(st s)e)(st s n)(st s c)(st s x)(st s h)(st s V)(st s H)(st s L)(st s K)
 (st s D)(st s E)(st s p)(st s T)(st s g).
Proof. unfold PhysicalConversion.point,CertificateLabels.paired,GradeInduction.typed,CertificateLabels.row;cbn[subst_formula];
 rewrite SourceCapPacket.joined_sub,!fact_subst;reflexivity. Qed.
Lemma point_ren e n c x h V H L K D E p T g f:rename_formula f(PhysicalConversion.point e n c x h V H L K D E p T g)=
 PhysicalConversion.point(act(rn f)e)(rn f n)(rn f c)(rn f x)(rn f h)(rn f V)(rn f H)(rn f L)(rn f K)
 (rn f D)(rn f E)(rn f p)(rn f T)(rn f g).
Proof. unfold PhysicalConversion.point;cbn[rename_formula];rewrite SourceCapPacket.joined_ren,SignedGraft.pair_ren;reflexivity. Qed.
Lemma payload_sub e V H L K n D E c T g s:subst_formula s(payload e V H L K n D E c T g)=
 payload(act(st s)e)(st s V)(st s H)(st s L)(st s K)(st s n)(st s D)(st s E)(st s c)(st s T)(st s g).
Proof. unfold payload,cap;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;cbn[st];rewrite ceiling_sub.
 unfold PhysicalConversion.point,SourceCapPacket.joined,act;cbn beta;unfold PassScopePacket.fields;rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity.
Qed.
Lemma payload_ren e V H L K n D E c T g f:rename_formula f(payload e V H L K n D E c T g)=
 payload(act(rn f)e)(rn f V)(rn f H)(rn f L)(rn f K)(rn f n)(rn f D)(rn f E)(rn f c)(rn f T)(rn f g).
Proof. unfold payload,cap;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename.
 cbn[rn];rewrite ceiling_ren;unfold PhysicalConversion.point,SourceCapPacket.joined,act;cbn beta;rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma small_payload e V H L K n D E c T g:bounded(payload e V H L K n D E c T g).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,PhysicalConversion.small_point. Qed.
Lemma pack G e V H L K n D E c T g x h p (P:derives G(PhysicalConversion.point e n c x h V H L K D E p T g)):
 derives G(payload e V H L K n D E c T g).
Proof.
 pose(typed:=and_left _ _ _ (and_right _ _ _ P)).
 pose(ready:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ P)))).
 pose(a:=SignedRows.regs[p;h;x]);eapply(ArithmeticWitnessAssignments.witnesses G 3 _ _ a).
 - intros [|[|[|i]]] hi;try lia; eapply transitive.
   + exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 3 typed)).
   + apply ArithmeticDigitBounds.extend_left.
   + exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 ready)).
   + apply ArithmeticAdditionCancellation.extend_right.
   + exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 ready)).
   + apply ArithmeticAdditionCancellation.extend_right.
 - rewrite point_sub,!ArithmeticLocalAssignments.assign_up.
   unfold PhysicalConversion.point,SourceCapPacket.joined,act;cbn beta;rewrite !ArithmeticLocalAssignments.assign_up;exact P.
Qed.
Lemma from_stored G e L K V H n D E c p x h A B g cap
 (joined:derives G(SourceCapPacket.joined e n c x h))(written:derives G(stored L K V H n D E p x h A B g cap)):
 derives G(payload e V H L K n D E c B g).
Proof.
 eapply ex_elim;[exact written|];unfold shift_formula;rewrite payload_ren.
 match goal with |-derives (?F::?J)_=>pose(r:=and_right _ _ _ (here J F));
 pose proof(under _ F _ (renaming _ _ S joined))as source end.
 rewrite SourceCapPacket.joined_ren in source;eapply pack;apply and_intro;[exact source|exact r].
Qed.
Definition query e V H L K n D E c d C s T k cf A h g:=Imp(fact(e 1)(Succ(e 0))Tree[c;tj d C s T])
 (Imp(PhysicalConversion.formed(e 0)(e 1)(e 2)d C T k cf A h g)(payload e V H L K n D E c A g)).
Definition lift e V H L K n D E c d C s T B:=ArithmeticBoundedQuantifierBlocks.alls 5 B
 (query(act(up 5)e)(up 5 V)(up 5 H)(up 5 L)(up 5 K)(up 5 n)(up 5 D)(up 5 E)(up 5 c)(up 5 d)(up 5 C)
 (up 5 s)(up 5 T)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)).
Lemma lift_small e V H L K n D E c d C s T B:bounded(lift e V H L K n D E c d C s T B).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_imp;[|apply small_payload]].
 unfold PhysicalConversion.formed;apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|]].
 unfold ready_formula;apply bounded_and;[apply fact_bounded|apply bounded_and;constructor].
Qed.
Lemma query_sub e V H L K n D E c d C s T k cf A h g f:
 subst_formula f(query e V H L K n D E c d C s T k cf A h g)=
 query(act(st f)e)(st f V)(st f H)(st f L)(st f K)(st f n)(st f D)(st f E)(st f c)(st f d)(st f C)(st f s)(st f T)
 (st f k)(st f cf)(st f A)(st f h)(st f g).
Proof. unfold query,PhysicalConversion.formed;cbn[subst_formula];rewrite payload_sub,!fact_subst,formula_sub.
 unfold tj;cbn[map];rewrite !ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst,ArithmeticTypedVariable.unary_subst;reflexivity.
Qed.
Theorem specialize G e V H L K n D E c d C s T B k cf A h g (general:derives G(lift e V H L K n D E c d C s T B))
 (bounds:forall i,i<5->derives G(Le(SignedRows.regs[k;cf;A;h;g]i)B))
 (tree:derives G(fact(e 1)(Succ(e 0))Tree[c;tj d C s T]))
 (which:derives G(PhysicalConversion.formed(e 0)(e 1)(e 2)d C T k cf A h g)):
 derives G(payload e V H L K n D E c A g).
Proof.
 pose proof(ArithmeticUniversalBlocks.assigned 5 _ B _ _ bounds general)as Q.
 rewrite query_sub,!ArithmeticLocalAssignments.assign_up in Q;unfold query,PhysicalConversion.formed,payload,cap,act in Q;cbn beta in Q;
 unfold PhysicalConversion.point,SourceCapPacket.joined,act in Q;cbn beta in Q;
 rewrite !ArithmeticLocalAssignments.assign_up in Q;exact(imp_elim _ _ _ (imp_elim _ _ _ Q tree)which).
Qed.
Print Assumptions pack.
Print Assumptions from_stored.
Print Assumptions lift_small.
Print Assumptions specialize.
