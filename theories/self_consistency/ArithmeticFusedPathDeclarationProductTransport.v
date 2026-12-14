(** Reflect a product through an actual many-place offset and transport
    its two formation witnesses through the same typed prefix. The
    codomain uses the lifted cutoff and the shifted domain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOperations ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetReamount ArithmeticTypingOffsetCarrier ArithmeticTypedOffsetPrefix
 ArithmeticSelectedDeclarationTransport ArithmeticFusedSymbolicOffsetRoot ArithmeticFixedOriginInterpretation ArithmeticRankedProductOffset ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda
 ArithmeticOffsetShiftProgram ArithmeticOffsetShiftNodeView ArithmeticOffsetSubstitutionSetup ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticRelativeArgumentPruning ArithmeticTypingInversion ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNormalReadIdentity ArithmeticTypedSourceTransfer
 ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSourceModelWitnesses.
Module ArithmeticFusedPathDeclarationProductTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module R:=ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments. Module C:=ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Module P:=ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning. Module T:=ArithmeticOffsetShiftProgram.ArithmeticOffsetShiftProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation grade:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption]. Local Ltac take m h law:=let x:=fresh in pose proof(m _ h)as x;rewrite law in x;exact x.
Definition plan:P.plan Shift 3 TPi T.program [T.node_rule ArithmeticBinaryConstructors.PiNode].
Proof. do 3(eapply P.discard;[reflexivity|reflexivity|cbn;lia|]). apply P.keep;do 2(eapply P.discard;[reflexivity|reflexivity|cbn;lia|]);apply P.done. Defined.
Definition reflect G F k d X U V Z (mf:derives G(cond F))(op:derives G(off F k d X(pi U V)))
 (use:forall J f A B,mv G J f->derives J(Eq(rn f X)(pi A B))->derives J(off(O.rename_parameters f F)(rn f k)(rn f d)A(rn f U))->
 derives J(off(O.rename_parameters f F)(Succ(rn f k))(rn f d)B(rn f V))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(W:=O.offset_bound F). pose(R0:=ArithmeticOffsetSubstitutionSetup.offset_syntax(O.substitutions F)). pose(M:=O.offset_table F).
 pose(xs:=[k;d;X;pi U V]). pose(rule:=T.node_rule ArithmeticBinaryConstructors.PiNode).
 assert(view:derives G(ArithmeticRelativeHornActions.program_at [rule] W R0(Succ W)M(Succ W)(invoke Shift xs))).
 {eapply P.prune;[apply plan|reflexivity|eapply C.member_instance;[exact(ArithmeticTypingOffsetOperations.offset_model _ _ mf)|exact(and_left _ _ _ op)|exact(and_right _ _ _ op)]]. }
 eapply C.run;[|exact view]. split;[|exact tt];unfold C.branch,ArithmeticQuantifierBlocks.raise. pose(f:=fun i=>6+i).
 match goal with |-derives (?H::?L) _=>pose(J:=H::L);pose(m:=ArithmeticSourceModelWitnesses.under_block 6 G W H);pose(row:=here L H)end.
 pose(args:=R.argument J rule R0(Succ W)M(Succ W)Shift[Var 0;Var 1;pi(Var 2)(Var 3);pi(Var 4)(Var 5)]xs).
 pose(fk:=args 0 eq_refl row). pose(fd:=args 1 eq_refl row). pose(shape:=args 2 eq_refl row). pose proof(args 3 eq_refl row)as ends;cbn[nth xs]in ends;unfold ArithmeticClauseFormula.up in ends;rewrite ArithmeticBinaryConstructors.binary_rename in ends.
 pose(eu:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ ends). pose(ev:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ ends).
 pose(rec:=R.recursive_premise J rule R0(Succ W)M(Succ W)(invoke Shift xs)).
 pose(left:=rec 0 Shift[Var 0;Var 1;Var 2;Var 4]ltac:(cbn;lia)eq_refl row). pose(right:=rec 1 Shift[Succ(Var 0);Var 1;Var 3;Var 5]ltac:(cbn;lia)eq_refl row).
 eapply(use J f(Var 2)(Var 3)m);[apply symmetry;exact shape|eapply ArithmeticFactTransport.transport;[|exact left];eqs|eapply ArithmeticFactTransport.transport;[|exact right];repeat first[split|exact tt|apply eq_reflexivity|assumption|apply successor;exact fk]].
Qed.
Definition children G F k d A B U V (mf:derives G(cond F))(op:derives G(off F k d(pi A B)(pi U V))):derives G(And(off F k d A U)(off F(Succ k)d B V)).
Proof.
 eapply(reflect _ _ _ _ _ _ _ _ mf op);intros J f a b m eq first second;cbn[rename_formula];rewrite !ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in *.
 pose(es:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq). pose(et:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq).
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact first| |exact second];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption].
Qed.
Definition transport G F n D k E A B U V a i b j (mf:derives G(cond F))(prefix:derives G(pre F n D k E))(room:derives G(Le k(O.amount F)))(size:derives G(Le E(seed F)))
 (ranks:derives G(grade(src F)n D A B a i b j))(offset:derives G(off F Zero k(pi A B)(pi U V))):derives G(grade(dst F)(Add n k)E U V a i b j).
Proof.
 pose(kids:=children _ _ _ _ _ _ _ _ mf offset). eapply ex_elim;[exact(ArithmeticTypingOffsetReamount.construct _ _ _ mf room)|].
 match goal with |-derives (?W::?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G W);pose(good:=and_right _ _ _ (here L W))end.
 pose(M:=ArithmeticTypingOffsetReamount.at_amount(O.rename_parameters S F)(rn S k)(Var 0)). unfold shift_formula;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 pose proof(m _ ranks)as gr;rewrite ArithmeticRankedLookupInterfaces.grades_ren in gr. pose proof(m _ prefix)as pref;rewrite ArithmeticTypedOffsetPrefix.state_rename in pref.
 pose proof(m _ (and_left _ _ _ kids))as l;rewrite ArithmeticTypingOffsetOrigin.offset_rename in l. pose proof(m _ (and_right _ _ _ kids))as r;rewrite ArithmeticTypingOffsetOrigin.offset_rename in r.
 pose(ctx:=ArithmeticTypingOffsetCarrier.typed_context _ M(rn S n)(rn S D)(rn S A)(srt(rn S a))good(and_left _ _ _ (and_left _ _ _ gr))).
 exact(ArithmeticRankedProductOffset.components _ M(rn S n)(rn S D)Zero(rn S E)(rn S A)(rn S B)(rn S U)(rn S V)(rn S a)(rn S i)(rn S b)(rn S j)good
 (ArithmeticTypedOffsetPrefix.realize _ M(rn S n)(rn S D)(rn S E)good ctx pref(m _ size))gr l r).
Qed.
End ArithmeticFusedPathDeclarationProductTransport.
Print Assumptions ArithmeticFusedPathDeclarationProductTransport.transport.
