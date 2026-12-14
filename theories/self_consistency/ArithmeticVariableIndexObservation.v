(** A typed variable supplies its own numeric index in its existing
    syntax table. Split that index inside EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingInversion ArithmeticNormalizedProgram
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticFactTransport ArithmeticNormalHistoryTraversal ArithmeticDomainSyntax ArithmeticInductionSyntax.
Module ArithmeticVariableIndexObservation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar).
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Definition observe G P n D a T F (M:derives G (conditions P)) (V:derives G (typing P n D (var a) T))
 (use:forall J f i,ext G J f->derives J (raw (rename_parameters f P) Natural [rn f a;i])->derives J (rename_formula f F)):derives G F.
Proof.
 pose (W:=normal_bound P);pose (R:=syntax_table P);pose (d:=Succ(syntax_bound P));pose (tab:=normal_table P).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TVar W R d tab (Succ W) n D a T (normal_model _ _ M) V)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise.
 match goal with |-derives (?A::?K) _=>let rule:=constr:(ArithmeticNormalizedProgram.typing_variable) in let xs:=constr:([n;D;var a;T]) in
 pose (mv:=ArithmeticSourceModelWitnesses.under_block 5 G W A);
 pose proof (ArithmeticRelativeHornArguments.argument (A::K) rule R d tab (Succ W) (ArithmeticNormalizedProgram.slot ty) [Var 0;Var 1;var(Var 2);Var 4] xs 2 eq_refl (here _ _)) as e;
 pose proof (ArithmeticRelativeHornArguments.external_premise (A::K) rule R d tab (Succ W) (ArithmeticNormalizedProgram.query ty xs) 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as nv end.
 cbn [nth] in e;unfold up in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 eapply (use _ _ (Var 3) mv);eapply ArithmeticFactTransport.transport;[|exact nv];split;[eapply ArithmeticTreeDeductions.unary_injective;exact e|split;[apply eq_reflexivity|exact tt]].
Qed.
Definition split G P a i F (N:derives G (raw P Natural [a;i]))
 (z:forall J f,ext G J f->derives J (raw (rename_parameters f P) Natural [rn f a;Zero])->derives J (rename_formula f F))
 (s:forall J f k,ext G J f->derives J (raw (rename_parameters f P) Natural [rn f a;Succ k])->derives J (rename_formula f F)):derives G F.
Proof.
 eapply or_elim;[apply (ArithmeticNormalHistoryTraversal.split G i)| |].
 - assert (m:ext G (Eq i Zero::G) (fun j=>j)) by (intros X h;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact h).
   specialize (z _ _ m). rewrite ArithmeticInductionSyntax.rename_identity in z;apply z.
   pose proof (m _ N) as nn;rewrite fact_rename in nn.
   eapply ArithmeticFactTransport.transport;[|exact nn];split;[apply eq_reflexivity|split;[change (derives (Eq i Zero::G) (rename_formula (fun j=>j) (Eq i Zero)));rewrite ArithmeticInductionSyntax.rename_identity;apply here|exact tt]].
 - eapply ex_elim;[apply here|].
   match goal with |-derives (?A::_) _=>pose (U:=BEx i (Eq (shift_term i)(Succ(Var 0))));pose (m:=ArithmeticSourceModelWitnesses.under_binder (U::G) A) end.
   eapply (s _ S (Var 0));[intros X d;apply m,under;exact d|].
   eapply ArithmeticFactTransport.transport;[|pose proof (m _ (under G U _ N)) as nn;rewrite fact_rename in nn;exact nn].
   split;[apply eq_reflexivity|split;[eapply and_right;apply here|exact tt]].
Qed.
End ArithmeticVariableIndexObservation.
Print Assumptions ArithmeticVariableIndexObservation.observe.
Print Assumptions ArithmeticVariableIndexObservation.split.
