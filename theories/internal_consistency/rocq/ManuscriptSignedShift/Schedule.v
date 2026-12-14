(** The first 64 levels fund old endpoint scopes. The next two blocks
    of 256 levels fund every rewritten constructor and the final tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions ArithmeticFiniteSetActions.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSignedShift Require Export ShiftFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition middle z:=it 64 z.
Definition shifts z:=it 256(middle z).
Definition receiver z:=it 256(shifts z).
Definition storage z:=it 8(receiver z).
Definition params V H W R z M X U P T L i:=nth i[V;H;W;R;middle z;M;shifts z;X;U;P;T;L]Zero.
Local Lemma fee G (g:term->term) t b h (fit:derives G(Le t b))(sub:subst_term(fun _=>t)(g(Var 0))=g t)
 (cost:ArithmeticTermTowerBounds.height(g(Var 0))<=h):derives G(Le(g t)(it h b)).
Proof. pose proof(ArithmeticTermTowerBounds.expression_bound(g(Var 0))G(fun _=>t)b(fun _=>fit))as B;rewrite sub in B;
 eapply transitive;[exact B|apply ArithmeticTermTowerBounds.height_monotone,cost]. Qed.
Theorem ready G V H W R z M X U P T L (v:derives G(Le V z))(w:derives G(Le W z))
 (large:derives G(Le(receiver z)U))(six:derives G(Le(receiver z)T))
 (tables:derives G(models(params V H W R z M X U P T L))):derives G(setup(params V H W R z M X U P T L)).
Proof.
 apply and_intro;[exact tables|];unfold prices,params;cbn[nth].
 assert(B:derives G(Le(regs V)(middle z)))by(apply(fee G regs V z 64 v);[reflexivity|vm_compute;lia]).
 repeat apply and_intro.
 - eapply transitive;[exact w|apply ArithmeticTermTowerBounds.increasing].
 - apply(fee G ArithmeticScopeCarrier.scope_limit W z 64 w);[apply ArithmeticScopeCarrier.scope_limit_subst|vm_compute;lia].
 - apply(fee G ArithmeticShiftEnvelopes.limit _ _ 256 (reflexive G(middle z)));[apply ArithmeticShiftEnvelopes.limit_subst|vm_compute;lia].
 - apply ArithmeticTermTowerBounds.monotone,B.
 - eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|exact large].
 - eapply transitive;[|exact large];apply(fee G ArithmeticRawSubstitutionModelSyntax.target _ _ 256(reflexive G(shifts z)));
   [apply ArithmeticRawSubstitutionModelSyntax.target_subst|vm_compute;lia].
 - exact six.
Qed.
Lemma heights G z:derives G(And(Le(receiver z)(it 576 z))(Le(storage z)(it 584 z))).
Proof. apply and_intro;apply reflexive. Qed.
Lemma table_room G z t (fit:derives G(Le t(receiver z))):derives G(Le(ArithmeticFiniteSetActions.capacity(Succ t))(storage z)).
Proof. apply(fee _ (fun v=>ArithmeticFiniteSetActions.capacity(Succ v)) _ _ 8 fit);[reflexivity|vm_compute;lia]. Qed.
Print Assumptions ready.
Print Assumptions heights.
