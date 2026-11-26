(** Every original variable-headed operator either keeps a variable
    head or its physical output extends the real replacement by
    applications. The second alternative identifies the actual
    selected numeral at the same cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseArguments ArithmeticQuantifierBlocks
 ArithmeticConstructorInversion ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableValues ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopySpineClosed
 ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticFusedOccurrenceCopySpinePrefix ArithmeticFusedOccurrenceCopySpinePrefixCopy ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpinePrefixOperators.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation var:=(unary TVar). Local Abbreviation rm:=ArithmeticCheckerFacts.model.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation prefix:=ArithmeticFusedOccurrenceCopySpinePrefix.prefix.
Definition fields D W R k arg c i:=nth i[D;W;R;k;arg;c]Zero.
Definition claim (p:fs)t:=Or(inert(p 0)t)(And(raw(p 2)(Succ(p 1))Natural[p 5;p 3])(prefix(p 0)(p 4)t)).
Definition tracked (p:fs)t:=Or(inert(p 0)t)(And(raw(p 2)(Succ(p 1))Natural[p 5;p 3])(And(Le(p 4)(p 0))(prefix(p 0)(p 4)t))).
Definition action p(_ _:term)t(_ _ _:term):=tracked p t.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l i j=>ltac:(apply bounded_or;[apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded|apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and;[apply bounded_le|apply ArithmeticFusedOccurrenceCopySpinePrefix.prefix_bounded]]]))
 (fun p q d n t l i j e=>ltac:(unfold action,tracked;repeat rewrite e;reflexivity))
 (fun p d n t l i j g=>ltac:(unfold action,tracked;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticCheckerFacts.fact_rename,ArithmeticFusedOccurrenceCopySpinePrefix.prefix_ren;reflexivity))
 (fun p d n t l i j g=>ltac:(unfold action,tracked;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_sub,ArithmeticCheckerFacts.fact_subst,ArithmeticFusedOccurrenceCopySpinePrefix.prefix_sub;reflexivity)).
Local Abbreviation holds:=ArithmeticFusedOccurrenceCopySpinePrefix.holds.
Definition root G p u q(B:derives G(Le u(p 0))):ArithmeticHornCases.branch(clause q)G(p 1)(p 2)(Succ(p 1))(invoke Substitute[p 3;p 4;var(p 5);u])(tracked p u).
Proof.
 unfold ArithmeticHornCases.branch,raise;set(g:=fun i=>local_count(clause q)+i).
 match goal with |-derives (?H::?J) _=>set(K:=H::J);pose(m:=ArithmeticSourceModelWitnesses.under_block(local_count(clause q))G(p 1)H);pose(src:=here J H)end.
 change(derives K(rename_formula g(holds motive p u)));unfold holds;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 pose(eq:=output_equation K q(p 2)(Succ(p 1))(p 3)(p 4)(p 5)u src).
 pose(cmp:=fun i=>ArithmeticClauseArguments.argument K(clause q)(p 2)(Succ(p 1))Substitute[Var 0;Var 1;var(Var 2);output q][p 3;p 4;var(p 5);u]i(head_exact q)src).
 destruct q;[apply or_left|apply or_right,and_intro|apply or_left].
 - eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[exact eq|apply ArithmeticFusedOccurrenceCopySpineClosed.variable;eapply left_equality;[apply symmetry;exact eq|exact(m _ B)]].
 - pose(a:=cmp 0);pose proof(cmp 2)as b;cbn [nth]in b;unfold up in b;rewrite ArithmeticArgumentPruning.unary_rename in b.
   eapply ArithmeticFactTransport.transport;[|exact(input_fact K Selected(p 2)(Succ(p 1))_ src)];split;[eapply ArithmeticTreeDeductions.unary_injective;exact b|split;[exact a|exact tt]].
 - pose(a:=cmp 1);pose(e:=transitivity _ _ _ _ (symmetry _ _ _ a)eq).
   apply and_intro;[eapply left_equality;[apply symmetry;exact e|exact(m _ B)]|].
   pose proof(eq_subst K (rn g(p 4))(rn g u)(prefix(shift_term(rn g(p 0)))(shift_term(rn g(p 4)))(Var 0)))as shift.
   unfold inst in shift;rewrite !ArithmeticFusedOccurrenceCopySpinePrefix.prefix_sub in shift;cbn [subst_term replace_zero]in shift;rewrite !instantiate_shift_term in shift.
   eapply shift;[eapply transitivity;[apply symmetry;exact a|exact eq]|apply ArithmeticFusedOccurrenceCopySpinePrefix.head].
 - eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[exact eq|apply ArithmeticFusedOccurrenceCopySpineClosed.variable;eapply left_equality;[apply symmetry;exact eq|exact(m _ B)]].
Defined.
Definition variable G p u(M:derives G(rm(p 1)(p 2)(Succ(p 1))))(B:derives G(Le u(p 0)))(E:derives G(raw(p 2)(Succ(p 1))Substitute[p 3;p 4;var(p 5);u])):derives G(tracked p u).
Proof. eapply ArithmeticHornCases.run;[|exact(ArithmeticConstructorInversion.substitution_invert G TVar(p 1)(p 2)(Succ(p 1))(p 3)(p 4)(p 5)u M E)].
 split;[exact(root G p u Below B)|split;[exact(root G p u Selected B)|split;[exact(root G p u Above B)|exact tt]]]. Defined.
Theorem track G D W R k arg c t u(M:derives G(rm W R(Succ W)))(F:derives G(prefix D(var c)t))(H:derives G(Le(var c)D))(T:derives G(Le t D))(B:derives G(Le u D))
 (E:derives G(raw R(Succ W)Substitute[k;arg;t;u])):derives G(tracked(fields D W R k arg c)u).
Proof.
 pose(p:=fields D W R k arg c);eapply(ArithmeticFusedOccurrenceCopySpinePrefixCopy.through G motive p(var c)t u M);[|exact F|exact H|exact T|exact B| |exact E].
 - intros J g f x mv room h0.
   eapply or_elim;[exact h0|apply or_left;eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact room|apply here]|apply or_right,and_intro;[eapply and_left;apply here|apply and_intro;[eapply and_left;eapply and_right;apply here|eapply ArithmeticFusedOccurrenceCopySpinePrefix.append;[apply under;exact room|do 2 eapply and_right;apply here]]]].
 - apply ArithmeticFusedOccurrenceCopySpinePrefixCopy.intro;intros J g out mv room sub;rewrite ArithmeticArgumentPruning.unary_rename in sub;pose proof(mv _ M)as m;rewrite ArithmeticCheckerFacts.model_rename in m;exact(variable J(ren g p)out m room sub).
Qed.
Theorem classify G D W R k arg c t u(M:derives G(rm W R(Succ W)))(F:derives G(prefix D(var c)t))(H:derives G(Le(var c)D))(T:derives G(Le t D))(B:derives G(Le u D))
 (E:derives G(raw R(Succ W)Substitute[k;arg;t;u])):derives G(claim(fields D W R k arg c)u).
Proof.
 eapply or_elim;[exact(track G D W R k arg c t u M F H T B E)|apply or_left,here|apply or_right,and_intro;[eapply and_left;apply here|do 2 eapply and_right;apply here]].
Qed.
End ArithmeticFusedOccurrenceCopySpinePrefixOperators.
Print Assumptions ArithmeticFusedOccurrenceCopySpinePrefixOperators.classify.
