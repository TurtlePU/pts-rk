(** Original variable at precisely the deleted slot. Both offset rows are
    in the caller's physical table and use the incoming classifier output. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedLookup Require Donor Classifier RootScope SelectedWalk.
From ManuscriptCutOffset Require Actions Allocate Bank Hidden Price.
From ManuscriptCutScope Require Tip.
From ManuscriptFundedDepth Require Depth.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutFrames CutSpine CutBranches.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier
 ArithmeticOffsetShiftProgram ArithmeticShiftCancellation ArithmeticModelCarrier ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticCallArguments ArithmeticOffsetShiftCoherenceSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation raw B R:=(model B R(Succ B)). Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation old e:= (fact(e 2)(Succ(e 1))). Local Abbreviation recv e:=(fact(e 6)(Succ(e 5))).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition params e (v:env)n:env:=fun j=>nth j[Bank.images(e 1);v 2;Bank.completion(e 1);v 3;e 5;e 6;e 14;v 1;Bank.source(e 1);v 0;n]Zero.
Definition offsets e w Y:=And(CutSpine.act_term false e Zero(w 5)(e 16)(w 4))(CutSpine.act_term false e Zero(w 5)(e 14)Y).
Lemma offsets_ren e w Y f:rename_formula f(offsets e w Y)=offsets(mapped(rn f)e)(mapped(rn f)w)(rn f Y).
Proof. unfold offsets,CutSpine.act_term;cbn [rename_formula];rewrite !ArithmeticOffsetShiftProgram.fact_rename;reflexivity. Qed.
Lemma complete G W:derives G(Le(Bank.completion W)(it 1024 W)).
Proof.
 eapply transitive;[exact(Price.complete G(Bank.images W))|].
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone,Price.images|].
 rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Theorem from_bank G e v w T seed n h Y
 (src:derives G(raw(e 1)(e 2)))(bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v)))
 (table:derives G(Actions.physical e))(room:derives G(Le(Bank.images(e 1))(e 19)))
 (write:derives G(Le(Workspace.price(Bank.completion(e 1)))(e 5)))(geo:derives G(CutFrames.geometry e))
 (op:derives G(old e Scope[n;e 16]))(dom:derives G(old e Scope[n;e 14]))(cap:derives G(Le(w 5)(e 1)))
 (trace:derives G(CutFrames.traces true e w T seed))(looked:derives G(old e Lookup[w 1;w 5;h]))
 (cut:derives G(recv e Substitute[w 5;w 4;h;Y])):derives G(offsets e w Y).
Proof.
 pose(P:=Actions.small e v);pose(p:=params e v n).
 apply and_intro;[exact(Donor.from_bank _ _ _ _ _ _ _ src bank table room geo op cap trace)|].
 pose(small:=ArithmeticOffsetSubstitutionSetup.source_model _ P bank).
 pose(include:=ArithmeticScopeCarrier.carrier_bound G(e 1)(Bank.source(e 1))(reflexive _ _)).
 pose(scope:=ArithmeticScopeCarrier.lift_fact _ _ _ _ _ Scope[n;e 14](reflexive _ _)src small dom).
 pose(dst:=ArithmeticOffsetSubstitutionSetup.target_model _ P bank).
 assert(b:derives G(SelectedWalk.funds e p))by
  (unfold SelectedWalk.funds;repeat first[exact(ArithmeticOffsetSubstitutionSetup.coherence_conditions _ P bank)|exact small|exact(reflexive G(Bank.images(e 1)))|exact scope|exact dst|exact write|exact include|apply and_intro]).
 pose(selected:=SelectedWalk.run _ e p w T seed b geo(eq_reflexivity _ _)cap trace).
 pose(l:=ArithmeticModelCarrier.original_fact G(e 1)(Bank.completion(e 1))(e 2)(v 3)Lookup[w 1;w 5;h]
  (transitive _ _ _ _ include(ArithmeticOffsetSubstitutionCarrier.source_to_raw _ P bank))src
  (ArithmeticOffsetSubstitutionSetup.raw_source_model _ P bank)looked).
 eapply Classifier.read;[exact selected|];intros J f mv y witness;cbn [CutSpine.act_term];rewrite ArithmeticOffsetShiftProgram.fact_rename.
 pose proof(mv _ l)as lookup;rewrite fact_rename in lookup.
 pose proof(mv _ cut)as sub;rewrite fact_rename in sub.
 pose proof(mv _ dst)as target;rewrite model_rename in target.
 pose(invar:=and_right _ _ _ witness).
 pose(sh:=SelectedLookup.use J _ _ _ _ _ _ _ _ invar lookup).
 pose(same:=ArithmeticShiftCancellation.cancel J _ _ _ _ y _ _ target sh sub).
 pose proof(mv _ bank)as b';rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename,Hidden.bank_ren in b'.
 pose proof(mv _ table)as tbl;rewrite Hidden.physical_ren in tbl.
 pose proof(mv _ room)as fee;cbn [rename_formula]in fee;rewrite Allocate.images_ren in fee.
 pose proof(and_left _ _ _ witness)as off.
 change(derives J(ArithmeticOffsetShiftProgram.fact(rn f(v 2))(Succ(rn f(Bank.images(e 1))))Zero(rn f(w 5))(rn f(e 14))y))in off.
 rewrite Allocate.images_ren in off.
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ same)|].
 exact(Actions.write J(mapped(rn f)e)(mapped(rn f)v)Zero(rn f(w 5))(rn f(e 14))y b' tbl fee off).
Qed.
Theorem at_tip G e w T seed n0 n h Y (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (floor:derives G(Le(it 1024(e 1))(e 7)))(width:derives G(Le(Bank.images(e 1))(e 19)))
 (root:derives G(old e Natural[e 12;n0]))(root_succ:derives G(old e Natural[e 15;Succ n0]))
 (op:derives G(old e Scope[n0;e 16]))(at_depth:derives G(old e Natural[w 0;n]))(ctx:derives G(old e Context[n;w 1]))
 (trace:derives G(CutFrames.traces true e w T seed))(looked:derives G(old e Lookup[w 1;w 5;h]))
 (cut:derives G(recv e Substitute[w 5;w 4;h;Y])):derives G(offsets e w Y).
Proof.
 pose(d:=Depth.from_frame G true e w T seed n0 n setup geo trace root root_succ at_depth).
 pose(src:=and_left _ _ _(and_right _ _ _ setup));pose(dst:=and_left _ _ _(and_left _ _ _ setup)).
 pose(dom:=RootScope.from_tip G e w T seed n0 n src geo(Depth.crossings d)trace(Depth.alignment d)ctx).
 assert(wq:derives G(Le(Workspace.price(e 7))(e 5)))by part(and_left _ _ _ setup).
 pose(cb:=transitive _ _ _ _(complete G(e 1))floor).
 pose(pay:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 G _ _ cb)wq).
 pose(fee:=transitive _ _ _ _ (Price.scheduled G(e 1))(transitive _ _ _ _ floor
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7))wq))).
 eapply(Allocate.with_bank G(e 1)(e 5)(e 6)_ dst fee);intros J f mv v bank;rewrite offsets_ren.
 pose proof(mv _ geo)as gm;rewrite Tip.geometry_ren in gm.
 pose proof(mv _ trace)as tr;rewrite Tip.trace_ren in tr.
 pose proof(mv _ src)as orig;rewrite model_rename in orig.
 pose proof(mv _ pay)as funded;cbn [rename_formula]in funded;rewrite ArithmeticTermTowerBounds.iterate_rename,Allocate.completion_ren in funded.
 pose proof(mv _ width)as iw;cbn [rename_formula]in iw;rewrite Allocate.images_ren in iw.
 assert(tbl:derives J(Actions.physical(mapped(rn f)e)))by exact(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ gm))))).
 pose proof(mv _ op)as arg;pose proof(mv _ dom)as A;pose proof(mv _ looked)as old_lookup;pose proof(mv _ cut)as subst.
 rewrite fact_rename in arg,A,old_lookup,subst.
 exact(from_bank J(mapped(rn f)e)v(mapped(rn f)w)(rn f T)(rn f seed)(rn f n0)(rn f h)(rn f Y)
   orig bank tbl iw funded gm arg A(mv _ (Depth.crossings d))tr old_lookup subst).
Qed.
Print Assumptions at_tip.
