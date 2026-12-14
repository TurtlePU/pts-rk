(** Advance the raw hidden classifier at the selected argument. If the
    decorated argument takes one real pass from x to v, the two instances
    [x]B and [v]B are related by an actual superdevelopment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticLiftedPassConstructors ArithmeticLiftedPassAgreementEffects
 ArithmeticProjectedRawInput ArithmeticGuardedSubstitutionSweep ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation
 ArithmeticFusedZeroSelection ArithmeticFusedZeroFrameProvider ArithmeticSourceModelWitnesses ArithmeticFusedSymbolicScopedPass.
Module ArithmeticFusedSymbolicClassifierAdvance.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation mod W R:=(model W R (Succ W)).
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation graph W R H:=(ArithmeticSuperdevelopment.model W R (Succ W) H). Local Abbreviation step:=ArithmeticWorkerBodyParallelProgram.pass.
Definition scope_of G W R n B x y Z (M:derives G (mod W R))(S:derives G (raw W R B x y))(sx:sc G n x)(sb:sc G (Succ n)B)
 (go:forall J f,mv G J f->sc J (rn f n)(rn f y)->derives J (rename_formula f Z)):derives G Z.
Proof.
 pose (C:=sum [n;x;B]);eapply (ArithmeticProjectedRawInput.observe G C n Zero x B Z sx sb (zero G n));[unfold C;ArithmeticFusedZeroSelection.pick|unfold C;ArithmeticFusedZeroSelection.pick|unfold C;ArithmeticFusedZeroSelection.pick|].
 intros J f z move val;destruct val as [T mt sr sz _];pose proof (move _ M) as mr;rewrite model_rename in mr.
 pose proof (move _ S) as sy;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in sy.
 pose (same:=ArithmeticLiftedPassAgreementEffects.raw J _ T (rn f W)(rn f R)(rn f x)(rn f B) z (rn f y) mt mr sr sy).
 destruct sz as [P [Q [mq sq]]];eapply (go J f move);exists P,Q;split;[exact mq|].
 eapply (ArithmeticFactTransport.transport _ _ _ Scope [rn f n;z]);[repeat split;first [apply eq_reflexivity|exact same]|exact sq].
Defined.
Record advanced G n B v old new:=Advanced {
  syntax:term; table:term; original:derives G (mod syntax table); value:derives G (raw syntax table B v new);
  region:term; entries:term; relation:term; checked:derives G (mod region entries); modelled:derives G (graph region entries relation);
  edge:derives G (step region relation n old new); before_scope:sc G n old; after_scope:sc G n new }.
Definition output G n B v old Z:=forall J f new,mv G J f->advanced J (rn f n)(rn f B)(rn f v)(rn f old)new->derives J (rename_formula f Z).
Definition carry G n B v old Z K f (m:mv G K f)(go:output G n B v old Z):
 output K (rn f n)(rn f B)(rn f v)(rn f old)(rename_formula f Z).
Proof.
 intros J h new mh val;rewrite ArithmeticDomainSyntax.rename_formula_comp;unfold rn in val;rewrite !rename_term_comp in val.
 exact (go J _ new (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mh) val).
Defined.
Definition compare_at G q W R W1 R1 n B x v old new Z (mq:derives G (frame q))(M:derives G (mod W R))(M1:derives G (mod W1 R1))
 (A:derives G (actual q n x v))(old_sub:derives G (raw W R B x old))(new_sub:derives G (raw W1 R1 B v new))
 (sb:sc G (Succ n) B)(sx:sc G n x)(so:sc G n old)(sn:sc G n new)(go:output G n B v old Z):derives G Z.
Proof.
 eapply (ArithmeticGuardedSubstitutionSweep.supply_optional G q q W R W1 R1 n B B x v old new Z mq mq M M1 (or_left _ _ _ (eq_reflexivity _ _)) A old_sub new_sub sb sx).
 intros J f m C T H mt mh edge;pose proof (m _ M1) as mm;rewrite model_rename in mm.
 pose proof (m _ new_sub) as rs;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in rs.
 apply (go J f (rn f new) m);exact (Advanced _ _ _ _ _ _ (rn f W1)(rn f R1) mm rs C T H mt mh edge
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m so)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sn)).
Defined.
Definition at_pass G q W R n B x v old Z (mq:derives G (frame q))(M:derives G (mod W R))(A:derives G (actual q n x v))
 (old_sub:derives G (raw W R B x old))(sb:sc G (Succ n)B)(sx:sc G n x)(sv:sc G n v)(so:sc G n old)(go:output G n B v old Z):derives G Z.
Proof.
 pose (C:=sum [n;v;B]);eapply (ArithmeticProjectedRawInput.observe G C n Zero v B Z sv sb (zero G n));[unfold C;ArithmeticFusedZeroSelection.pick|unfold C;ArithmeticFusedZeroSelection.pick|unfold C;ArithmeticFusedZeroSelection.pick|].
 intros J f new m res;destruct res as [T mt sr sn _].
 pose proof (m _ mq) as pf;rewrite frame_rename in pf. pose proof (m _ M) as mm;rewrite model_rename in mm.
 pose proof (m _ A) as av;rewrite actual_rename in av. pose proof (m _ old_sub) as rr;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in rr.
 eapply (compare_at J (ren f q)(rn f W)(rn f R) _ T (rn f n)(rn f B)(rn f x)(rn f v)(rn f old)new);[exact pf|exact mm|exact mt|exact av|exact rr|exact sr|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m so)|exact sn|exact (carry _ _ _ _ _ _ _ _ m go)].
Defined.
Theorem from_sweep G p W R n B x xl v vl old Z (T:derives G (tables p))(M:derives G (mod (p 3)(p 2)))(P:derives G (seen p n x xl v vl))
 (mr:derives G (mod W R))(old_sub:derives G (raw W R B x old))(sb:sc G (Succ n) B)(sx:sc G n x)(go:output G n B v old Z):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicScopedPass.realize G p n x xl v vl Z T M P sx);intros J f q m mq av sv.
 pose proof (m _ mr) as mm;rewrite model_rename in mm. pose proof (m _ old_sub) as rr;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in rr.
 pose (src:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx);pose (body:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb).
 eapply (scope_of J (rn f W)(rn f R)(rn f n)(rn f B)(rn f x)(rn f old) _ mm rr src body).
 intros K h mh so;pose proof (mh _ mq) as pf;rewrite frame_rename in pf. pose proof (mh _ mm) as m0;rewrite model_rename in m0.
 pose proof (mh _ av) as ap;rewrite actual_rename in ap. pose proof (mh _ rr) as rs;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in rs.
 eapply (at_pass K (ren h q) _ _ _ _ _ _ _ _ pf m0 ap rs (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ mh body)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ mh src)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ mh sv)so).
 exact (carry _ _ _ _ _ _ _ _ mh (carry _ _ _ _ _ _ _ _ m go)).
Qed.
End ArithmeticFusedSymbolicClassifierAdvance.
Print Assumptions ArithmeticFusedSymbolicClassifierAdvance.from_sweep.
