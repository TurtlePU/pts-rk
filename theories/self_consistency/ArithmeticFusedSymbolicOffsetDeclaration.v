(** A well-formed extended target context yields its actual normalized
    declaration and grade, as well as well-formedness of the parent. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets ArithmeticFusedCompactVariableOrigin ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticTypingContext ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning
 ArithmeticDomainDeductions.
Module ArithmeticFusedSymbolicOffsetDeclaration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation br:=ArithmeticRelativeHornCases.branch. Local Abbreviation arg:=ArithmeticRelativeHornArguments.argument.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition open0 G Z n D A X (model:derives G (conditions Z))(child:derives G (wf Z (Succ n)(xt D A)))
 (use:forall J f c cv,mv G J f->derives J (wf (rename_parameters f Z)(rn f n)(rn f D))->
  derives J (typed (rename_parameters f Z)(rn f n)(rn f D)(rn f A)(srt c))->derives J (num (rename_parameters f Z)c cv)->derives J (rename_formula f X)):derives G X.
Proof.
 set (R:=syntax_table Z);set(V:=normal_bound Z);set (B:=syntax_bound Z);set(T:=normal_table Z);pose (xs:=[Succ n;xt D A]).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticNormalizedFacts.invert G Wf V R (Succ B) T (Succ V) xs (normal_model _ _ model) child)].
 split;[|split;[|exact tt]].
 - unfold br,ArithmeticQuantifierBlocks.raise;apply false_elim.
   match goal with |-derives (?F::?C) _=>pose (e:=arg (F::C) wf_empty R (Succ B) T (Succ V) (slot Wf) [Zero;atom GEmpty] xs 0 eq_refl (here C F)) end.
   eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;exact e].
 - unfold br,ArithmeticQuantifierBlocks.raise. pose (f:=fun i=>5+i).
   match goal with |-derives (?F::?C) _=>pose (J:=F::C);pose (m:=ArithmeticSourceModelWitnesses.under_block 5 G V F);pose(here0:=here C F) end.
   pose (pick:=arg J wf_extend R (Succ B) T (Succ V) (slot Wf) [Succ(Var 0);xt(Var 1)(Var 2)] xs).
   pose (n1:=imp_elim _ _ _ (arithmetic J _ (successor_injective _ _))(pick 0 eq_refl here0)).
   pose proof (pick 1 eq_refl here0) as e;change (derives J (Eq (xt(Var 1)(Var 2))(rn f(xt D A)))) in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
   pose (ed:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ e). pose (ea:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ e).
   pose (q:=query Wf xs). pose (ct:=ArithmeticRelativeHornArguments.recursive_premise J wf_extend R (Succ B)T(Succ V)q 0 (slot Typing)
    [Var 0;Var 1;Var 2;srt(Var 3)] ltac:(cbn;lia)eq_refl here0).
   pose (cn:=ArithmeticRelativeHornArguments.recursive_premise J wf_extend R (Succ B)T(Succ V)q 1 (slot Normal)
    [Var 0;Var 2] ltac:(cbn;lia)eq_refl here0).
   pose (cv:=ArithmeticRelativeHornArguments.external_premise J wf_extend R (Succ B)T(Succ V)q 0 Natural
    [Var 3;Var 4] ltac:(cbn;lia)eq_refl here0).
   set (P:=rename_parameters f Z). pose proof (m _ model) as mm;rewrite conditions_rename in mm.
   assert (form:derives J (ty P (rn f n)(rn f D)(rn f A)(srt(Var 3)))) by (eapply ArithmeticFactTransport.transport;[|exact ct];eqs).
   eapply (use J f (Var 3)(Var 4)m);[eapply ArithmeticTypingContext.typing_context;[exact (normal_model _ _ mm)|exact form]|
   apply and_intro;[exact form|eapply ArithmeticFactTransport.transport;[|exact cn];eqs]|exact cv].
Qed.
End ArithmeticFusedSymbolicOffsetDeclaration.
Print Assumptions ArithmeticFusedSymbolicOffsetDeclaration.open0.
