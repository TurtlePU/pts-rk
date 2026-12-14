(** Actual argument, body and classifier judgment at a returning beta call.
    Each substitution and readback lives in the same paid pair of tables.
    Preservation for the generated body then needs only its typing judgment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSourceModelWitnesses
 ArithmeticTermTowerBounds ArithmeticTypedSourcePackets ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticNeutralClassifierReadback ArithmeticNeutralLiteralEndpoint
 ArithmeticCapturedBetaEndpoint ArithmeticTypedSourceTransfer ArithmeticSourceStageSelection ArithmeticCapturedIntermediate ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticTypedSourceParallelContractum ArithmeticApplicationResidualCases ArithmeticProjectedRawInput ArithmeticParallelPassViewSyntax ArithmeticParallelPassBounds ArithmeticCallCongruence.
Module ArithmeticCapturedLowerEntry.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation raw Q op vals:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op vals).
Local Abbreviation vals:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation recpt Q n a b z:=(ArithmeticNeutralClassifierReadback.receipt (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n a b z).
Local Abbreviation rhs Q n a b z x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n a b z x h).
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
(** n, context, operand, domain, codomain, body result, classifier result,
    and the codes and values of the domain and codomain grades. *)
Definition row Q (s:nat->term) b x h y j:=And (typed Q (s 0)(s 1)(s 2)(s 3))
 (And (typed Q (s 0)(s 1)(s 3)(srt(s 7)))(And (typed Q (Succ(s 0))(xt(s 1)(s 3)) b (s 4))
 (And (typed Q (Succ(s 0))(xt(s 1)(s 3))(s 4)(srt(s 9)))(And (typed Q (s 0)(s 1)(s 6)(srt(s 9)))
 (And (nf Q (s 0)(s 5))(And (vals Q (s 7)(s 8))(And (vals Q (s 9)(s 10))
 (And (rhs Q (s 0)(s 2) b (s 5) x h)(rhs Q (s 0)(s 2)(s 4)(s 6) y j))))))))).
Lemma row_ren Q s b x h y j f:rename_formula f (row Q s b x h y j)=row (rename_parameters f Q)(act f s)(rn f b)(rn f x)(rn f h)(rn f y)(rn f j).
Proof. unfold row,vals;cbn [rename_formula];rewrite !ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticHereditaryNormalSyntax.normal_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename,!fact_rename,!ArithmeticNeutralClassifierReadback.pair_ren;reflexivity. Qed.
Definition bounded_rows Q v s b:=ArithmeticBoundedQuantifierBlocks.exists_block 4 (it 3671 v)
 (row (up_parameters 4 Q)(act (fun i=>4+i) s)(up 4 b)(Var 3)(Var 2)(Var 1)(Var 0)).
Lemma bounded_ren Q v s b f:rename_formula f (bounded_rows Q v s b)=bounded_rows (rename_parameters f Q)(rn f v)(act f s)(rn f b).
Proof. unfold bounded_rows;rewrite ArithmeticBoundedClauseSyntax.block_rename,row_ren,ArithmeticTermTowerBounds.iterate_rename,ArithmeticBoundedClauseSyntax.up_rename.
 rewrite up_parameters_rename;unfold row,act;change (rename_term ?f (rename_term (fun i=>4+i) ?t)) with (rename_term f (up 4 t));repeat rewrite ArithmeticBoundedClauseSyntax.up_rename;reflexivity.
Qed.
Local Abbreviation fields Q s b:=(And (typed Q (s 0)(s 1)(s 2)(s 3))
 (And (typed Q (s 0)(s 1)(s 3)(srt(s 7)))(And (typed Q (Succ(s 0))(xt(s 1)(s 3)) b (s 4))
 (And (typed Q (Succ(s 0))(xt(s 1)(s 3))(s 4)(srt(s 9)))(And (typed Q (s 0)(s 1)(s 6)(srt(s 9)))
 (And (nf Q (s 0)(s 5))(And (vals Q (s 7)(s 8))(vals Q (s 9)(s 10))))))))).
Lemma field_ren Q s b f:rename_formula f (fields Q s b)=fields (rename_parameters f Q)(act f s)(rn f b).
Proof. unfold vals;cbn [rename_formula];rewrite !ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticHereditaryNormalSyntax.normal_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename,!fact_rename;reflexivity. Qed.
Definition bound_pair G Q v n a b z x h (wide:derives G (Le (Add (syntax_bound Q)(normal_bound Q))(it 3671 v)))(R:derives G (rhs Q n a b z x h)):
 derives G (And (Le x (it 3671 v))(Le h (it 3671 v))).
Proof. apply and_intro;eapply transitive;[|exact wide| |exact wide];eapply transitive.
 - apply reflects;exact (field_bound _ _ _ Substitute [Zero;a;b;x] 3 (and_left _ _ _ R)).
 - apply ArithmeticAdditionCancellation.extend_right.
 - apply reflects;exact (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;x;h;z] 2 (and_right _ _ _ R)).
 - apply ArithmeticDigitBounds.extend_left.
Qed.
Lemma row_sub Q s b x h y j f:subst_formula f (row Q s b x h y j)=row (map_parameters(subst_term f) Q)(fun i=>subst_term f(s i))(subst_term f b)(subst_term f x)(subst_term f h)(subst_term f y)(subst_term f j).
Proof. unfold row,typed,ty,nf,vals,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite !fact_subst,!ArithmeticNeutralClassifierReadback.pair_sub;reflexivity. Qed.
Definition pack G Q v s b x h y j (W:derives G (Le (Add (syntax_bound Q)(normal_bound Q))(it 3671 v)))
 (F:derives G (fields Q s b))(R:derives G (rhs Q (s 0)(s 2) b (s 5) x h))(C:derives G (rhs Q (s 0)(s 2)(s 4)(s 6) y j)):
 derives G (bounded_rows Q v s b).
Proof.
 pose proof (bound_pair _ _ _ _ _ _ _ _ _ W R) as rb;pose proof (bound_pair _ _ _ _ _ _ _ _ _ W C) as cb.
 unfold bounded_rows;eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>nth i [j;y;h;x] Zero)).
 - intros [|[|[|[|i]]]] bound;try lia;cbn [nth];first [get rb|get cb].
 - rewrite row_sub,ArithmeticLocalAssignments.assign_up.
   change (map_parameters (subst_term ?f) ?M) with (subst_parameters f M);rewrite parameters_assign;unfold row,act;change (rename_term (fun i=>4+i) ?t) with (up 4 t);repeat rewrite ArithmeticLocalAssignments.assign_up.
   cbn [subst_term nth];unfold row;repeat first [exact R|exact C|get F|apply and_intro].
Qed.
Definition paired G Q v s b (W:derives G (Le (Add (syntax_bound Q)(normal_bound Q))(it 3671 v)))
 (F:derives G (fields Q s b))(R:derives G (recpt Q (s 0)(s 2) b (s 5)))(C:derives G (recpt Q (s 0)(s 2)(s 4)(s 6))):derives G (bounded_rows Q v s b).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact R|];intros J f x h m rx rh;rewrite bounded_ren.
 pose proof (m _ C) as c;rewrite ArithmeticNeutralClassifierReadback.receipt_ren in c;pose proof (m _ F) as fld;rewrite field_ren in fld.
 assert (rw:derives J (rhs (rename_parameters f Q)(rn f(s 0))(rn f(s 2))(rn f b)(rn f(s 5)) x h)) by (apply and_intro;assumption).
 pose proof (m _ W) as w;cbn [rename_formula rename_term] in w;rewrite ArithmeticTermTowerBounds.iterate_rename in w.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact c|];intros K g y j mv sy sj;rewrite bounded_ren.
 eapply pack;[pose proof (mv _ w) as pw;cbn [rename_formula rename_term] in pw;rewrite ArithmeticTermTowerBounds.iterate_rename in pw;exact pw|pose proof (mv _ fld) as pf;rewrite field_ren in pf;exact pf|pose proof (mv _ rw) as pr;rewrite ArithmeticNeutralClassifierReadback.pair_ren in pr;exact pr|apply and_intro;[exact sy|exact sj]].
Qed.
End ArithmeticCapturedLowerEntry.
Print Assumptions ArithmeticCapturedLowerEntry.paired.
