(** A variable head survives an arbitrary offset and cutoff. Only the
    shifted left child is needed at an application; the argument may
    contain any raw redexes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticRankedOccurrenceInduction
 ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCases ArithmeticOffsetShiftNodeView ArithmeticHornProofs ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFusedOccurrenceCopyVariableSpine
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineInduction ArithmeticFusedOccurrenceCopySpineFlow ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticFusedOccurrenceCopyVariableSpine.row. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyVariableSpine.model.
Local Abbreviation off:=ArithmeticOffsetShiftProgram.fact. Local Abbreviation om:=ArithmeticOffsetShiftProgram.model. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation rooms:=ArithmeticFusedOccurrenceCopySpineInduction.rr. Local Abbreviation rel:=ArithmeticFusedOccurrenceCopySpineInduction.rel. Local Abbreviation smaller:=ArithmeticFusedOccurrenceCopySpineFlow.smaller.
Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp).
Definition env D Z W R U i:=nth i[D;Z;W;R;U]Zero.
Definition action(p:fs)k t a u (_ _:term):=off(p 4)(Succ(p 2))k a t u.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p k t a u h z=>ltac:(apply ArithmeticCheckerFacts.fact_bounded))
 (fun p q k t a u h z e=>ltac:(unfold action;repeat rewrite e;reflexivity))
 (fun p k t a u h z f=>ltac:(unfold action;rewrite ArithmeticOffsetShiftProgram.fact_rename;reflexivity))
 (fun p k t a u h z f=>ltac:(unfold action;rewrite ArithmeticOffsetShiftProgram.fact_subst;reflexivity)).
Definition tables(p:fs):=om(p 2)(p 3)(Succ(p 2))(p 4)(Succ(p 2)).
Definition code (above:bool):=if above then ArithmeticOffsetShiftProgram.above_rule else ArithmeticOffsetShiftProgram.below_rule.
Definition out (above:bool):=if above then Var 4 else Var 2.
Definition locals (above:bool):=ArithmeticClauseFormula.local_count(ArithmeticRelativeHornSyntax.body(code above)).
Definition leaf G D Z W R U k a x u above(T:derives G(model D Z))(B:derives G(Le u D)):ArithmeticRelativeHornCases.branch(code above) G W R(Succ W)U(Succ W)(ArithmeticOffsetShiftProgram.query k a(var x)u)(row D Z u).
Proof.
 unfold ArithmeticRelativeHornCases.branch,raise;set(f:=fun i=>locals above+i).
 match goal with |-derives (?H::?J) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_block (locals above)G W H);pose(hit:=here J H);
 assert(E:derives(H::J)(Eq(var(out above))(rn f u)))by(exact(ArithmeticRelativeHornArguments.argument _ (code above)_ _ _ _ Shift[Var 0;Var 1;var(Var 2);var(out above)][k;a;var x;u]3 ltac:(destruct above;reflexivity)hit))end.
 change(derives _ (rename_formula f(row D Z u)))||idtac.
 rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren;pose proof(mv _ T)as table;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in table.
 eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[exact E|eapply ArithmeticFusedOccurrenceCopyVariableSpine.variable_at;[exact table|eapply left_equality;[apply symmetry;exact E|exact(mv _ B)]]].
Defined.
Definition variable G p k x a u h(T:derives G(model(p 0)(p 1)))(M:derives G(tables p))(B:derives G(Le u(p 0)))(E:derives G(rel motive p k(var x)a u h)):derives G(row(p 0)(p 1)u).
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact(ArithmeticOffsetShiftCases.leaf_invert G true(p 2)(p 3)(Succ(p 2))(p 4)(Succ(p 2))k a x u M E)].
 split;[exact(leaf G(p 0)(p 1)(p 2)(p 3)(p 4)k a x u false T B)|split;[exact(leaf G(p 0)(p 1)(p 2)(p 3)(p 4)k a x u true T B)|exact tt]].
Defined.
Definition application G p k f x a u h(T:derives G(model(p 0)(p 1)))(M:derives G(tables p))(B:rooms G(p 0)k a u h)(IH:smaller G motive p f)(E:derives G(rel motive p k(app f x)a u h)):derives G(row(p 0)(p 1)u).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2(p 2));[|exact(ArithmeticOffsetShiftNodeView.node_view G ArithmeticBinaryConstructors.AppNode(p 2)(p 3)(Succ(p 2))(p 4)k a f x u M E)].
 unfold raise;set(g:=fun i=>2+i);match goal with |-derives (?H::?J) _=>set(K:=H::J);pose(mv:=ArithmeticSourceModelWitnesses.under_block 2 G(p 2)H);pose(source:=here J H)end.
 rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren;pose(eq:=and_left _ _ _ source);pose(child:=and_left _ _ _ (and_right _ _ _ source)).
 pose proof(mv _ T)as table;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in table.
 eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[apply symmetry;exact eq|].
 assert(room0:derives K(Le(app(Var 1)(Var 0))(rn g(p 0)))) by (eapply left_equality;[exact eq|exact(mv _(B 1 ltac:(lia)))]).
 eapply ArithmeticFusedOccurrenceCopyVariableSpine.application_at;[exact table|exact room0|].
 eapply(IH K g(rn g k)(rn g a)(Var 1)Zero mv);[|exact child].
 intros[|[|[|[|i]]]] b;[apply zero|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact room0]|exact(mv _(B 2 ltac:(lia)))|exact(mv _(B 3 ltac:(lia)))|lia].
Defined.
Theorem at_table G D Z W R U k a t u(T:derives G(model D Z))(M:derives G(om W R(Succ W)U(Succ W)))(K:derives G(Le k D))(A:derives G(Le a D))(B:derives G(Le u D))
 (E:derives G(off U(Succ W)k a t u))(H:derives G(row D Z t)):derives G(row D Z u).
Proof.
 pose(p:=env D Z W R U);eapply(ArithmeticFusedOccurrenceCopySpineFlow.through G motive p k t a u Zero T);[|intros[|[|[|[|i]]]] b;[apply zero|exact B|exact A|exact K|lia]|exact H|exact E].
 constructor;[intros J g q mv ep c0 x l0 z a0 ib r0|intros J g q mv ep c0 f x l0 z a0 ib ih r0].
 all:assert(m:derives J(tables q))by(pose proof(mv _ M)as obs;rewrite ArithmeticOffsetShiftProgram.model_rename in obs;unfold tables;repeat rewrite ep;exact obs);
 assert(n:derives J(model(q 0)(q 1)))by(rewrite(ep 0),(ep 1);pose proof(mv _ T)as obs;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in obs;exact obs).
 - exact(variable J q c0 x l0 z a0 n m(ib 1 ltac:(lia))r0).
 - exact(application J q c0 f x l0 z a0 n m ib ih r0).
Qed.
Theorem move G D W R U k a t u(M:derives G(om W R(Succ W)U(Succ W)))(K:derives G(Le k D))(A:derives G(Le a D))(B:derives G(Le u D))(E:derives G(off U(Succ W)k a t u))(H:derives G(inert D t)):derives G(inert D u).
Proof. apply ArithmeticFusedOccurrenceCopySpineClosed.intro;intros J g Z mv small T;pose proof(mv _ M)as m;rewrite ArithmeticOffsetShiftProgram.model_rename in m.
 pose proof(mv _ E)as e;rewrite ArithmeticOffsetShiftProgram.fact_rename in e;pose proof(mv _ H)as h;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in h.
 exact(at_table J(rn g D)Z(rn g W)(rn g R)(rn g U)(rn g k)(rn g a)(rn g t)(rn g u)T m(mv _ K)(mv _ A)(mv _ B)e(ArithmeticFusedOccurrenceCopySpineClosed.at_table J _ _ Z small T h)).
Qed.
End ArithmeticFusedOccurrenceCopySpineOffset.
Print Assumptions ArithmeticFusedOccurrenceCopySpineOffset.move.
