(** The fixed-rank receipt for a hidden normal type, with a real raw
    substitution and arbitrary de Bruijn cutoff, from original typings. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticArgumentPruning
 ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticSelectedDeclarationHead ArithmeticSelectedStampSupply
 ArithmeticProjectedRawInput ArithmeticTermTowerBounds ArithmeticProjectedNormalInputs ArithmeticProjectedNestedHistories ArithmeticTypedSourceTransfer ArithmeticTypedSourceParallelEntries
 ArithmeticDevelopedIndexedClassifier ArithmeticFusedSymbolicClassifierRank ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticDevelopedHiddenRank.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation srt:=(unary TSort). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation lk:=ArithmeticTypedEnvironmentSyntax.lookup. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frm S X:=(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)). Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation ranked:=ArithmeticFusedSymbolicClassifierRank.ranked.
Definition inputs P n k C D T c A a u V b i d:=And(nf P(Succ n)T)(And(ty P(Succ n)C T(srt c))(And(lk P C k A)(And(sorted P(Succ n)C A a i)
 (And(nf P n u)(And(ty P n D u V)(And(sorted P n D V b i)(And(Le k n)(Le i d)))))))).
Lemma inputs_ren P n k C D T c A a u V b i d f:rename_formula f(inputs P n k C D T c A a u V b i d)=
 inputs(rename_parameters f P)(rn f n)(rn f k)(rn f C)(rn f D)(rn f T)(rn f c)(rn f A)(rn f a)(rn f u)(rn f V)(rn f b)(rn f i)(rn f d).
Proof. unfold inputs,lk;cbn [rename_formula rename_term];rewrite !ArithmeticHereditaryNormalSyntax.normal_rename,!ArithmeticTypedEnvironmentSyntax.typing_rename,
 !ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticArgumentPruning.unary_rename,fact_rename;reflexivity. Qed.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let u:=constr:(and_right _ _ _ H)in field u].
Local Ltac lift m H law:=let a:=fresh in pose proof(m _ H)as a;rewrite law in a;exact a.
Definition offer G P n k u T d Z:=forall J f y,mv G J f->val J(rn f(normal_bound P))(rn f n)(rn f k)(rn f u)(rn f T)y->
 ranked J(rn f d)(rn f n)y->derives J(rename_formula f Z).
Definition at_rows G X S n k C D T c A a u V b i d Z (M:derives G(ready X))(F:derives G(frm S X))
 (data:derives G(inputs(obs X)n k C D T c A a u V b i d))(go:offer G(obs X)n k u T d Z):derives G Z.
Proof.
 pose(P:=obs X). pose(m0:=and_left _ _ _ M). pose(mt:=ArithmeticTypedSourceTransfer.joint G P m0).
 assert(N:derives G(nf P(Succ n)T))by field data. assert(U:derives G(nf P n u))by field data.
 assert(cut:derives G(Le k n))by field data.
 eapply(ArithmeticProjectedNormalInputs.with_inputs G P P n u T Z mt mt N U);intros J f m su st.
 eapply(ArithmeticProjectedRawInput.observe J(rn f(normal_bound P))(rn f n)(rn f k)(rn f u)(rn f T)_ su st(m _ cut)
 (m _ (ArithmeticTypedSourceParallelEntries.field G P n u 0 U))(m _ (ArithmeticTypedSourceParallelEntries.field G P n u 1 U))
 (m _ (ArithmeticTypedSourceParallelEntries.field G P(Succ n)T 1 N))).
 intros K g y more raw;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in raw.
 pose(mg:=join _ _ _ _ _ m more). pose(fg:=fun j=>g(f j)). pose(Y:=ren fg X).
 pose proof(mg _ data)as data0;rewrite inputs_ren in data0. pose proof(mg _ F)as next;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in next.
 pose(scope:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more su);repeat rewrite rename_term_comp in scope.
 destruct raw as [R ok op sy bound];pose(W:=ArithmeticTermTowerBounds.iterate 153 (rn fg(normal_bound P))).
 eapply(ArithmeticDevelopedIndexedClassifier.at_raw K Y _ (rn fg n)(rn fg k)(rn fg C)(rn fg D)(rn fg T)(rn fg c)(rn fg A)(rn fg a)(rn fg u)(rn fg V)(rn fg b)(rn fg i)(rn fg d)y W R _
 ltac:(lift mg M ArithmeticSelectedStampLeaves.ready_ren)next);[field data0|field data0|field data0|field data0|field data0|field data0|field data0|field data0|field data0|exact scope|exact sy|exact ok|exact op|].
 intros L h mh row;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in row.
 pose(raw:=ArithmeticProjectedRawInput.Value K(rn fg(normal_bound P))(rn fg n)(rn fg k)(rn fg u)(rn fg T)y R ok op sy bound).
 pose(ra:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ L h mh raw);repeat rewrite rename_term_comp in ra.
 exact(go L _ _ (join _ _ _ _ _ mg mh)ra row).
Qed.
Theorem from_typings G P n k C D T c A a u V b i d Z (mp:derives G(conditions P))(data:derives G(inputs P n k C D T c A a u V b i d))
 (go:offer G P n k u T d Z):derives G Z.
Proof.
 eapply(ArithmeticSelectedStampSupply.supply G P Z mp);intros J f S F R L H m Q M sf _ _.
 pose(X:=Settings Q F R L H). eapply(at_rows J X S(rn f n)(rn f k)(rn f C)(rn f D)(rn f T)(rn f c)(rn f A)(rn f a)(rn f u)(rn f V)(rn f b)(rn f i)(rn f d)_ M sf ltac:(lift m data inputs_ren)).
 intros K g y more raw rr;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rr.
 change(val K(rn g(rn f(normal_bound P)))(rn g(rn f n))(rn g(rn f k))(rn g(rn f u))(rn g(rn f T))y)in raw;repeat rewrite rename_term_comp in raw.
 exact(go K _ y(join _ _ _ _ _ m more)raw rr).
Qed.
End ArithmeticDevelopedHiddenRank.
Print Assumptions ArithmeticDevelopedHiddenRank.from_typings.
