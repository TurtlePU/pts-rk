(** Original substitution preserves a variable head when the replacement
    also has a variable head. Only its physical occurrences in the
    resulting spine need to fit the spine table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticConstructorInversion ArithmeticHornCases ArithmeticHornProofs
 ArithmeticClauseFormula ArithmeticClauseArguments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSubstitutionVariableCases ArithmeticSubstitutionNodeView ArithmeticRankedOccurrenceInduction
 ArithmeticFusedOccurrenceCopyVariableSpine ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineInduction ArithmeticFusedOccurrenceCopySpineFlow ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation row:=ArithmeticFusedOccurrenceCopyVariableSpine.row. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyVariableSpine.model.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation rm:=ArithmeticCheckerFacts.model. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation rooms:=ArithmeticFusedOccurrenceCopySpineInduction.rr. Local Abbreviation rel:=ArithmeticFusedOccurrenceCopySpineInduction.rel. Local Abbreviation smaller:=ArithmeticFusedOccurrenceCopySpineFlow.smaller.
Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp).
Definition env D Z W R k arg i:=nth i[D;Z;W;R;k;arg]Zero.
Definition action(p:fs)(_ t _:term)u (_ _:term):=raw(p 3)(Succ(p 2))Substitute[p 4;p 5;t;u].
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p c t a u h z=>ltac:(apply ArithmeticCheckerFacts.fact_bounded))
 (fun p q c t a u h z e=>ltac:(unfold action;repeat rewrite e;reflexivity))
 (fun p c t a u h z f=>ltac:(unfold action;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity))
 (fun p c t a u h z f=>ltac:(unfold action;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity)).
Definition admit_operand D Z arg:=Imp(Le arg D)(row D Z arg).
Definition leaf G D Z W R k arg x u q(T:derives G(model D Z))(B:derives G(Le u D))(A:derives G(admit_operand D Z arg)):
 ArithmeticHornCases.branch(clause q) G W R(Succ W)(invoke Substitute[k;arg;var x;u])(row D Z u).
Proof.
 unfold ArithmeticHornCases.branch,raise;set(g:=fun i=>local_count(clause q)+i).
 match goal with |-derives (?H::?J) _=>set(K:=H::J);pose(m:=ArithmeticSourceModelWitnesses.under_block (local_count(clause q))G W H);pose(r:=here J H)end.
 rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren;pose proof(m _ T)as tbl;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in tbl.
 pose(E:=output_equation K q R(Succ W)k arg x u r);pose(P:=ArithmeticClauseArguments.argument K(clause q)R(Succ W)Substitute[Var 0;Var 1;var(Var 2);output q][k;arg;var x;u]1(head_exact q)r).
 destruct q;[| |];eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[exact E| | | |exact E|].
 - eapply ArithmeticFusedOccurrenceCopyVariableSpine.variable_at;[exact tbl|eapply left_equality;[apply symmetry;exact E|exact(m _ B)]].
 - eapply transitivity;[apply symmetry;exact P|exact E].
 - eapply imp_elim;[pose proof(m _ A)as a;unfold admit_operand in a;cbn [rename_formula]in a;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren in a;exact a|].
   eapply left_equality;[eapply transitivity;[apply symmetry;exact E|exact P]|exact(m _ B)].
 - eapply ArithmeticFusedOccurrenceCopyVariableSpine.variable_at;[exact tbl|eapply left_equality;[apply symmetry;exact E|exact(m _ B)]].
Defined.
Definition variable G p c x l u a(T:derives G(model(p 0)(p 1)))(M:derives G(rm(p 2)(p 3)(Succ(p 2))))(A:derives G(admit_operand(p 0)(p 1)(p 5)))(B:derives G(Le u(p 0)))(E:derives G(rel motive p c(var x)l u a)):derives G(row(p 0)(p 1)u).
Proof.
 eapply ArithmeticHornCases.run;[|exact(ArithmeticConstructorInversion.substitution_invert G TVar (p 2)(p 3)(Succ(p 2))(p 4)(p 5)x u M E)].
 split;[exact(leaf G(p 0)(p 1)(p 2)(p 3)(p 4)(p 5)x u Below T B A)|split;[exact(leaf G(p 0)(p 1)(p 2)(p 3)(p 4)(p 5)x u Selected T B A)|split;[exact(leaf G(p 0)(p 1)(p 2)(p 3)(p 4)(p 5)x u Above T B A)|exact tt]]].
Defined.
Definition application G p c f x l u a(T:derives G(model(p 0)(p 1)))(M:derives G(rm(p 2)(p 3)(Succ(p 2))))(B:rooms G(p 0)c l u a)(IH:smaller G motive p f)(E:derives G(rel motive p c(app f x)l u a)):derives G(row(p 0)(p 1)u).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3(p 2));[|exact(ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.AppNode(p 2)(p 3)(p 4)(p 5)f x u M E)].
 unfold raise;set(g:=fun i=>3+i);match goal with |-derives (?H::?J) _=>set(K:=H::J);pose(mv:=ArithmeticSourceModelWitnesses.under_block 3 G(p 2)H);pose(source:=here J H)end.
 rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren;pose(eq:=and_left _ _ _ source);pose(child:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ source))).
 pose proof(mv _ T)as table;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in table.
 eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[apply symmetry;exact eq|].
 assert(room0:derives K(Le(app(Var 2)(Var 1))(rn g(p 0))))by(eapply left_equality;[exact eq|exact(mv _(B 1 ltac:(lia)))]).
 eapply ArithmeticFusedOccurrenceCopyVariableSpine.application_at;[exact table|exact room0|].
 eapply(IH K g Zero Zero(Var 2)Zero mv);[|exact child].
 intros[|[|[|[|i]]]] b;[apply zero|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact room0]|apply zero|apply zero|lia].
Defined.
Theorem at_table G D Z W R k arg t u(T:derives G(model D Z))(M:derives G(rm W R(Succ W)))(A:derives G(admit_operand D Z arg))(B:derives G(Le u D))
 (E:derives G(raw R(Succ W)Substitute[k;arg;t;u]))(H:derives G(row D Z t)):derives G(row D Z u).
Proof.
 pose(p:=env D Z W R k arg);eapply(ArithmeticFusedOccurrenceCopySpineFlow.through G motive p Zero t Zero u Zero T);[|intros[|[|[|[|i]]]] b;[apply zero|exact B|apply zero|apply zero|lia]|exact H|exact E].
 constructor;[intros J g q mv eq c x l z a bound obs|intros J g q mv eq c f x l z a bound ih obs].
 all:assert(m:derives J(rm(q 2)(q 3)(Succ(q 2))))by(rewrite(eq 2),(eq 3);pose proof(mv _ M)as v;rewrite ArithmeticCheckerFacts.model_rename in v;exact v);
 assert(n:derives J(model(q 0)(q 1)))by(rewrite(eq 0),(eq 1);pose proof(mv _ T)as v;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in v;exact v).
 - eapply variable;[exact n|exact m| |exact(bound 1 ltac:(lia))|exact obs].
   unfold admit_operand;rewrite(eq 0),(eq 1),(eq 5);pose proof(mv _ A)as v;unfold admit_operand in v;cbn [rename_formula]in v;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren in v;exact v.
 - exact(application J q c f x l z a n m bound ih obs).
Qed.
Theorem move G D W R k arg t u(M:derives G(rm W R(Succ W)))(A:derives G(Imp(Le arg D)(inert D arg)))(B:derives G(Le u D))
 (E:derives G(raw R(Succ W)Substitute[k;arg;t;u]))(H:derives G(inert D t)):derives G(inert D u).
Proof.
 apply ArithmeticFusedOccurrenceCopySpineClosed.intro;intros J g Z mv small T;pose proof(mv _ M)as m;rewrite ArithmeticCheckerFacts.model_rename in m.
 pose proof(mv _ E)as e;rewrite ArithmeticCheckerFacts.fact_rename in e;pose proof(mv _ H)as h;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in h.
 eapply(at_table J(rn g D)Z(rn g W)(rn g R)(rn g k)(rn g arg)(rn g t)(rn g u)T m);[|exact(mv _ B)|exact e|eapply ArithmeticFusedOccurrenceCopySpineClosed.at_table;[exact small|exact T|exact h]].
 apply imp_intro;eapply ArithmeticFusedOccurrenceCopySpineClosed.at_table;[apply under;exact small|apply under;exact T|].
 eapply imp_elim;[apply under;pose proof(mv _ A)as a;cbn [rename_formula]in a;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in a;exact a|apply here].
Qed.
End ArithmeticFusedOccurrenceCopySpineSubstitution.
Print Assumptions ArithmeticFusedOccurrenceCopySpineSubstitution.move.
