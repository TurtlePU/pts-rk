(** Trace a lambda produced by an actual substitution to the source body or
    the selected argument. The selected branch identifies its raw numeral
    and the exact substitution output. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeDeductions
 ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticOperationLeaves ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedSubstitutionVariable ArithmeticSubstitutionNodeView ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticCopiedLambdaOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation var:=(unary TVar).
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Definition impossible_node G q W R k x a b A B (diff:q<>LamNode)(M:derives G (raw W R (Succ W)))
 (O:derives G (check R (Succ W) Substitute [k;x;binary (tag q) a b;lam A B])):derives G Bot.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticSubstitutionNodeView.node_view G q W R k x a b (lam A B) M O)].
 match goal with |-derives (?F::?D) _=>pose (J:=F::D);pose proof (and_left J _ _ (here D F)) as eq end.
 change (derives J (Eq (rn (fun i=>3+i)(lam A B))(binary (tag q)(Var 2)(Var 1)))) in eq;rewrite binary_rename in eq.
 destruct q;try contradiction. all:eapply ArithmeticTreeDeductions.unary_distinct;[|exact eq];discriminate.
Qed.
Definition retained G t X:=forall J f A b,ext G J f->derives J (Eq (rn f t)(lam A b))->derives J (rename_formula f X).
Definition selected G W R k x t A b X:=forall J f c,ext G J f->derives J (Eq (rn f t)(var c))->
 derives J (check (rn f R)(Succ(rn f W)) Natural [c;rn f k])->derives J (Eq (rn f x)(lam (rn f A)(rn f b)))->derives J (rename_formula f X).
Theorem observe G p d n t l g h W R k x A b X (P:derives G (model_at p))(T:derives G (entry p d n t l g h))
 (M:derives G (raw W R (Succ W)))(O:derives G (check R (Succ W) Substitute [k;x;t;lam A b]))
 (keep:retained G t X)(arg:selected G W R k x t A b X):derives G X.
Proof.
 eapply (invert G p d n t l g h);[exact P|exact T|];intros J f mv kind s bounds ed en et el eg eh test rows.
 pose proof (mv _ M) as mm;rewrite ArithmeticCheckerFacts.model_rename in mm.
 pose proof (mv _ O) as oo;rewrite ArithmeticCheckerFacts.fact_rename in oo;cbn [map] in oo;rewrite binary_rename in oo.
 assert (sub:derives J (check (rn f R)(Succ(rn f W)) Substitute [rn f k;rn f x;source kind s;lam (rn f A)(rn f b)])).
 { eapply ArithmeticFactTransport.transport;[|exact oo];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact et]. }
 destruct kind as [[]|[]|[]].
 - eapply (ArithmeticRankedSubstitutionVariable.observe J (rn f W)(rn f R)(rn f k)(rn f x)(s 2)(lam (rn f A)(rn f b)));[exact mm|exact sub| |].
   + intros K z higher i name w num cut bad;rewrite binary_rename in bad;apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact bad];discriminate.
   + intros K z w num hit;rewrite binary_rename in hit;repeat rewrite rename_term_comp in hit;rewrite ArithmeticDomainSyntax.rename_formula_comp.
     pose proof (w _ et) as e;change (derives K (Eq (rn z (var (s 2)))(rn z(rn f t)))) in e;rewrite ArithmeticArgumentPruning.unary_rename,rename_term_comp in e.
     repeat rewrite rename_term_comp in num.
     eapply (arg K (fun i=>z(f i))(rn z(s 2))(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv w));[apply symmetry;exact e|exact num|exact hit].
 - apply false_elim;pose proof (ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ mm sub) as bad;eapply ArithmeticTreeDeductions.unary_distinct;[|exact bad];discriminate.
 - eapply (keep J f (s 2)(s 3) mv);apply symmetry;exact et.
 - apply false_elim;eapply (impossible_node _ PiNode);[discriminate|exact mm|exact sub].
 - apply false_elim;eapply (impossible_node _ AppNode);[discriminate|exact mm|exact sub].
 - apply false_elim;eapply (impossible_node _ AppNode);[discriminate|exact mm|exact sub].
Qed.
End ArithmeticCopiedLambdaOrigin.
Print Assumptions ArithmeticCopiedLambdaOrigin.observe.
