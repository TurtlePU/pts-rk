(** Every bounded property of the original 18 coordinates can be transported
    along actual captured lambda paths. The target context is the first
    coordinate, followed by all seventeen source/observation fields. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicPlateauInduction
 ArithmeticFusedSymbolicPathPrices ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorCode ArithmeticFusedPathClosure ArithmeticParallelPassObservation
 ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticTermTowerBounds
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments StructuralCodes.
Module ArithmeticFusedSymbolicPathInvariant.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation bound:=ArithmeticFusedSymbolicSiteGraph.bound. Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation point:=ArithmeticFusedSymbolicSiteStep.point.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation lim:=ArithmeticFusedSymbolicSiteGraph.ceiling.
Local Abbreviation val:=(ArithmeticFusedSymbolicVectorClock.value 18). Local Abbreviation pred:=(ArithmeticFusedSymbolicVectorCode.predicate 18).
Local Abbreviation slots:=ArithmeticFusedSymbolicPathPrices.slots. Local Abbreviation member:=ArithmeticFiniteComprehension.member. Local Abbreviation xt:=(binary GExtend).
Definition preserve G Q p q A env:=forall J f s D a v,mv G J f->derives J (st (rename_parameters f Q)(ren f p)(ren f q)s)->
 derives J (point (rename_parameters f Q)(ren f p)(ren f q)s a v)->derives J (val A (ren f env)(slots D s))->
 derives J (val A (ren f env)(slots (xt D(v 17))v)).
Lemma val_comp A env s f g:val A (ren g(ren f env))s=val A (ren (fun i=>g(f i))env)s.
Proof. apply ArithmeticFusedSymbolicVectorClock.value_ext;[intro j;apply ArithmeticEquality.rename_term_comp|reflexivity]. Qed.
Definition lift G Q p q A env J f (m:mv G J f)(method:preserve G Q p q A env):preserve J (rename_parameters f Q)(ren f p)(ren f q)A(ren f env).
Proof. intros K g s D a v go old ed base;rewrite ArithmeticFusedSymbolicPlateauInduction.state_comp in old;rewrite ArithmeticFusedSymbolicPlateauInduction.point_comp in ed;
 rewrite val_comp in base|-*;exact (method K (fun i=>g(f i))s D a v (ArithmeticSourceStageSelection.compose _ _ _ _ _ m go) old ed base). Defined.
Definition introduce G Q p q U (go:forall J f s D a v,mv G J f->derives J (Le D (bound (rename_parameters f Q)(ren f p)(ren f q)))->
 derives J (Le(v 17)(bound (rename_parameters f Q)(ren f p)(ren f q)))->derives J (st (rename_parameters f Q)(ren f p)(ren f q)s)->
 derives J (point (rename_parameters f Q)(ren f p)(ren f q)s a v)->derives J (member (rn f U)(vertex s D))->
 derives J (member(rn f U)(vertex v (xt D(v 17))))):derives G (ArithmeticFusedSymbolicSiteGraph.closed Q p q U).
Proof. unfold ArithmeticFusedSymbolicSiteGraph.closed;apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro;set(f:=fun j=>37+j).
 match goal with |-derives ?J _=>assert(m:mv G J f) by (intros F d;do 3 apply under;apply ArithmeticBoundedQuantifierBlocks.push;exact d) end.
 eapply (go _ f (fun i=>Var(2+i))(Var 0)(Var 1)(fun i=>Var(19+i))m);
 [rewrite <-ArithmeticFusedSymbolicSiteGraph.bound_ren;do 3 apply under;apply ArithmeticClauseAssignments.variable_bound;lia|
 rewrite <-ArithmeticFusedSymbolicSiteGraph.bound_ren;do 3 apply under;apply ArithmeticClauseAssignments.variable_bound;lia|
 do 2 apply under;apply here|apply under,here|apply here]. Qed.
Definition closed G Q p q U A env (table:derives G (ArithmeticFiniteSets.realizes (pred (lim Q p q)A env)U(Succ(lim Q p q))))
 (method:preserve G Q p q A env):derives G (ArithmeticFusedSymbolicSiteGraph.closed Q p q U).
Proof. apply introduce;intros J f s D a v m d0 v17 old ed mem;pose proof (m _ table) as tt;
 rewrite ArithmeticFiniteSetActions.realizes_rename,ArithmeticFusedSymbolicVectorCode.ren_pred in tt;
 unfold lim in tt;cbn [rename_term] in tt;rewrite !ArithmeticTermTowerBounds.iterate_rename,!ArithmeticFusedSymbolicSiteGraph.bound_ren in tt.
 pose (before:=ArithmeticFusedSymbolicPathPrices.original _ _ _ _ _ _ d0 old).
 pose (after:=ArithmeticFusedSymbolicPathPrices.raised _ _ _ _ _ _ _ d0 v17 (and_left _ _ _ ed)).
 pose (prior:=ArithmeticFusedSymbolicVectorCode.get J 18 _ A _ _ _ (slots D s) tt before mem).
 pose (ch:=slots (xt D(v 17))v).
 exact (ArithmeticFusedSymbolicVectorCode.put J 18 _ A _ _ _ ch tt after (ArithmeticFusedSymbolicPathPrices.slot _ 18 _ ch after)(method J f s D a v m old ed prior)).
Qed.
Definition travel G Q p q root D0 s D A env (b:bounded A)(start:derives G (val A env(slots D0 root)))
 (history:derives G (path Q p q (vertex root D0)s D))(method:preserve G Q p q A env):derives G (val A env(slots D s)).
Proof.
 eapply (ArithmeticFusedSymbolicVectorCode.unpack G 18 (lim Q p q)A env (slots D s));
 change (derives G (ArithmeticFusedSymbolicVectorCode.test 18 (lim Q p q)A env (vertex s D)));rewrite <-ArithmeticFusedSymbolicVectorCode.inst_pred.
 eapply ArithmeticFusedPathClosure.induction;[apply ArithmeticFusedSymbolicVectorCode.bounded_test;exact b|exact history| |].
 - rewrite ArithmeticFusedSymbolicVectorCode.inst_pred;apply (ArithmeticFusedSymbolicVectorCode.pack G 18 (lim Q p q)A env (slots D0 root));
   [exact (ArithmeticFusedSymbolicPathPrices.slot _ 18 _ (slots D0 root)(and_left _ _ _ history))|exact start].
 - intros J f m U tt;rewrite ArithmeticFusedSymbolicSiteGraph.guard_ren,ArithmeticFusedSymbolicSiteGraph.guard_inst.
   rewrite ArithmeticFusedSymbolicVectorCode.ren_pred in tt;unfold lim in tt;rewrite !ArithmeticTermTowerBounds.iterate_rename,!ArithmeticFusedSymbolicSiteGraph.bound_ren in tt.
   exact (closed _ _ _ _ _ A (ren f env)tt (lift _ _ _ _ _ _ _ _ m method)).
Qed.
End ArithmeticFusedSymbolicPathInvariant.
Print Assumptions ArithmeticFusedSymbolicPathInvariant.travel.
