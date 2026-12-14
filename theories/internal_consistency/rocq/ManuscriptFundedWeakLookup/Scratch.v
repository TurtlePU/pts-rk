(** Compact the final receiving context once. Every intermediate destination
    context is recovered inside that same raw model by context inversion. *)
From ManuscriptFundedWeakLookup Require Import Funds.
From ManuscriptCutOffset Require Price.
From PTSrk.SelfConsistency Require Import ArithmeticFusedContextRecovery ArithmeticOriginalModelExistence
 ArithmeticDomainSyntax ArithmeticCallSyntax ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Definition width b:=it 128 b.
Definition bill n D:=ArithmeticFusedContextRecovery.capacity(invoke Context[n;D]).
Lemma context_fits G n D b (np:derives G(Le n b))(dp:derives G(Le D b)):derives G(Le(bill n D)(width b)).
Proof.
 pose(f:=fun j:nat=>match j with 0=>n|_=>D end).
 assert(fit:forall j,derives G(Le(f j)b))by(intros [];assumption).
 pose(h:=ArithmeticTermTowerBounds.expression_bound(bill(Var 0)(Var 1))G f b fit).
 unfold bill in h;rewrite ArithmeticFusedContextRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst in h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma serial G b:derives G(Le(ArithmeticSerializationBounds.limit(width b))(it 1024 b)).
Proof.
 pose(h:=ArithmeticTermTowerBounds.expression_bound(ArithmeticSerializationBounds.limit(Var 0))G(fun _=>width b)(width b)(fun _=>reflexive _ _)).
 eapply transitive;[exact h|]. unfold width;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma heads G b:derives G(Le(it ArithmeticOffsetLookupBudget.height(width b))(it 1024 b)).
Proof. unfold width;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Lemma images G W:derives G(Le(Bank.images W)(it 1024 W)).
Proof. eapply transitive;[apply Price.images|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. Qed.

Theorem models G W Q R b Z (dst:derives G(raw Q R))(room:derives G(Le(Bank.receiver W)Q))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall M v,
 derives J(raw(width(rn f b))M)->derives J(ArithmeticOffsetSubstitutionSetup.conditions(Bank.instance(rn f W)(rn f Q)(rn f R)v))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Allocate.with_bank G W Q R Z dst room);intros J f mv v bank.
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model J(width(rn f b))(Succ(width(rn f b))))|].
 match goal with |-derives (?F::?K) _=>pose(nv:=ArithmeticSourceModelWitnesses.under_binder J F);pose(small:=and_right _ _ _(here K F))end.
 pose proof(nv _ bank)as a;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename in a.
 pose(e:=fun j:nat=>nth j[Zero;rn f W;Zero;Zero;Zero;rn f Q;rn f R]Zero).
 change (Bank.instance(rn f W)(rn f Q)(rn f R)v) with (Actions.small e v) in a;rewrite Hidden.bank_ren in a.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 refine(use _ (fun j=>S(f j)) _ (Var 0)(mapped shift_term v) _ _).
 - intros F pr;pose proof(nv _ (mv _ pr))as h;rewrite ArithmeticDomainSyntax.rename_formula_comp in h;exact h.
 - replace (width(rn (fun j=>S(f j))b)) with (shift_term(width(rn f b))) by (unfold width,shift_term;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticEquality.rename_term_comp;reflexivity);exact small.
 - change(Actions.small(act S e)(act S v)) with (Bank.instance(shift_term(rn f W))(shift_term(rn f Q))(shift_term(rn f R))(mapped shift_term v)) in a.
   unfold shift_term in a;rewrite !ArithmeticEquality.rename_term_comp in a;exact a.
Qed.
Print Assumptions models.
