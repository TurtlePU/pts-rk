From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticPairSquaring ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticAdditionAssociativity ArithmeticFormulaActions ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.
From PTSrk.FiniteObservations Require Import ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation small z:=(iterate 500 (cap z)).
Definition reserve G z:=derives G(setup z).
Ltac component h:=first [exact h|exact(and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in component t].
Lemma setup_ren z f:rename_formula f(setup z)=setup(CostProgram.act f z).
Proof. unfold setup;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArgumentSelection.model_rename,
 WalkProgram.model_ren,!iterate_rename;reflexivity. Qed.
Lemma start_ren z i d xs ds f:rename_formula f(start z i d xs ds)=start(CostProgram.act f z)(rn f i)(rn f d)(rn f xs)(rn f ds).
Proof. reflexivity. Qed.
Ltac walk_rewrite:=rewrite ?result_ren,?point_ren,?start_ren,?setup_ren,?fact_rename;
 cbn [map rename_term];rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename.
Ltac carry mv h:=let t:=fresh in pose proof(mv _ h) as t;unfold source,raw,reserve in t;rewrite ?result_ren,?point_ren,?start_ren,?setup_ren,?fact_rename in t;
 cbn [map rename_term] in t;rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in t;clear h;rename t into h.
Lemma ambient G z (M:reserve G z):derives G(Le (small z)(z 5)).
Proof. eapply transitive;[apply increasing|component M]. Qed.
Lemma fits_raw G z x (D:derives G(Le x(z 7))):derives G(Le x(small z)).
Proof. eapply transitive;[apply BankBounds.raw_fit,D|apply increasing]. Qed.
Lemma fits_bank G z i x (L:derives G(Le i(z 7)))(D:derives G(budget (z 7)i x)):derives G(Le x(small z)).
Proof. eapply transitive;[eapply BankBounds.fits_limit;[apply successor_right,L|exact D]|apply increasing]. Qed.
Lemma fits_body G z d e (D:derives G(Le d(z 7)))(E:derives G(Le e(ArithmeticPairSquaring.square d))):derives G(Le e(small z)).
Proof. eapply transitive;[exact E|]. assert(F:Rows.fits G (cap z) [d]) by (split;[apply BankBounds.raw_fit,D|exact tt]).
 Rows.charge G (cap z) [d] F (Mul (Var 0)(Var 0)).
Qed.
Lemma write G z op a (M:reserve G z)(B:forall j,derives G(Le(a j)(small z)))
 (C:facts G(z 5)(z 6)(WalkProgram.children op a))(D:facts G(z 4)(z 2)(original op a))
 (T:derives G(condition op a)):derives G(ask(z 6)(z 5)(WalkProgram.output op a)).
Proof.
 eapply WalkProgram.install;[component M|intro j;eapply transitive;[apply B|apply ambient,M]|exact C|exact D|exact T|].
 eapply transitive;[|component M].
 pose proof(expression_bound (request(WalkProgram.output op Var)) G a (small z) B) as p.
 destruct op. all:eapply transitive;[exact p|apply (height_monotone _ 500);vm_compute;lia].
Qed.
Lemma total_capacity G z i d xs ds (S:derives G(start z i d xs ds)):
 Rows.fits G (small z) [i;xs;ds].
Proof.
 pose (l:=and_left _ _ _ S). assert(I:derives G(Le i(z 7))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact l]).
 split;[apply fits_raw,I|split;[eapply fits_bank;[exact I|part 1 S]|split;[eapply fits_bank;[exact I|component S]|exact tt]]].
Qed.
Lemma use_task G z tag k u b y a E q d i xs ds (M:reserve G z) (T:derives G(task z tag a E y q d))
 (C:derives G(raw z Substitute[k;u;b;y])) (S:derives G(start z i d xs ds)):derives G(result z tag k b q d i xs ds).
Proof. pose(p:=total_capacity _ _ _ _ _ _ S). set(v:=choose [ds;xs;i;b;u;k]).
 assert(B:forall j,j<6->derives G(Le(v j)(z 5))).
 { intros [|[|[|[|[|[|j]]]]]] len;try lia. all:eapply transitive;[|apply ambient,M].
   all:first [exact(Rows.field_at _ _ _ 2 p)|exact(Rows.field_at _ _ _ 1 p)|exact(Rows.field_at _ _ _ 0 p)|
   apply fits_raw;eapply transitive;[first [exact(Rows.within _ _ _ _ _ 0 C)|exact(Rows.within _ _ _ _ _ 1 C)|exact(Rows.within _ _ _ _ _ 2 C)]|component M]]. }
 pose proof(ArithmeticUniversalBlocks.assigned 6 G _ _ v B T) as t;rewrite args_sub,!ArithmeticLocalAssignments.assign_up in t.
 unfold args,sub,CostProgram.act in t;fold (up 6) in t.
 assert(F:forall j,subst_term (ArithmeticLocalAssignments.assign 6 v)(up 6(z j))=z j) by (intro;apply ArithmeticLocalAssignments.assign_up).
 unfold raw,start,WalkSyntax.result,WalkSyntax.point,graph,sub,CostProgram.act in t;fold (up 6) in t;rewrite !F in t.
 exact(imp_elim _ _ _ (imp_elim _ _ _ t C) S).
Qed.
