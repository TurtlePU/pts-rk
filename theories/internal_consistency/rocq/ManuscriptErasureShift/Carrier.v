(** The first block pays source and Church scope. Signed Shift supplies the
    two original auxiliaries and the constructor bounds above it. *)
From Stdlib Require Import List Lia.
From ManuscriptSignedShift Require Schedule.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureShift Require Export Resources.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition start z:=it 256 z.
Definition receiver z:=Schedule.receiver(start z).
Definition storage z:=Schedule.storage(start z).
Definition params V H W R z:=Schedule.params V H W R(start z).
Lemma wider G V z (b:derives G(Le V z)):derives G(Le V(start z)).
Proof. eapply transitive;[exact b|apply ArithmeticTermTowerBounds.increasing]. Qed.
Lemma fee G g t b h (fit:derives G(Le t b))(sub:subst_term(fun _=>t)(g(Var 0))=g t)
 (cost:ArithmeticTermTowerBounds.height(g(Var 0))<=h):derives G(Le(g t)(it h b)).
Proof. pose proof(ArithmeticTermTowerBounds.expression_bound(g(Var 0))G(fun _=>t)b(fun _=>fit))as B;rewrite sub in B;
 eapply transitive;[exact B|apply ArithmeticTermTowerBounds.height_monotone,cost]. Qed.
Theorem ready G V H W R z M X U P T L(v:derives G(Le V z))(w:derives G(Le W z))
 (u:derives G(Le(receiver z)U))(t:derives G(Le(receiver z)T))(models:derives G(ShiftFrame.models(params V H W R z M X U P T L))):
 derives G(funded(params V H W R z M X U P T L)).
Proof.
 apply and_intro;[exact(Schedule.ready _ _ _ _ _ _ _ _ _ _ _ _ (wider _ _ _ v)(wider _ _ _ w)u t models)|].
 unfold params,Schedule.params;cbn [List.nth];repeat apply and_intro.
 - eapply transitive;[apply ArithmeticTermTowerBounds.monotone,v|apply(ArithmeticTermTowerBounds.increasing 64)].
 - apply(fee G ArithmeticScopeCarrier.scope_limit V (start z)64 (wider _ _ _ v));[apply ArithmeticScopeCarrier.scope_limit_subst|vm_compute;lia].
 - eapply transitive;[apply ArithmeticTermTowerBounds.monotone,v|apply ArithmeticTermTowerBounds.height_monotone with(j:=320);lia].
 - eapply transitive;[|exact u];apply(fee G ArithmeticShiftEnvelopes.limit _ _ 256(reflexive _ _));[apply ArithmeticShiftEnvelopes.limit_subst|vm_compute;lia].
Qed.
Lemma heights G z:derives G(And(Le(receiver z)(it 832 z))(Le(storage z)(it 840 z))).
Proof. apply and_intro;apply reflexive. Qed.
Print Assumptions ready.
Print Assumptions heights.
