(** Eliminate the finite sorted reachability guard at actual decoded sites.
    Every bounded arithmetic formula on the 13 site fields is available
    for induction along either product branch. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicSortedGraph ArithmeticFusedSymbolicSortedEdge ArithmeticFusedSymbolicSortedReach
 ArithmeticFusedSymbolicSortedTerminals ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorCode ArithmeticFusedPathClosure ArithmeticParallelPassObservation
 ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint
 ArithmeticTermTowerBounds ArithmeticBoundedQuantifierBlocks.
Module ArithmeticFusedSymbolicSortedPathInvariant.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation bound:=ArithmeticFusedSymbolicSortedSite.bound. Local Abbreviation state:=ArithmeticFusedSymbolicSortedSite.state. Local Abbreviation edge:=ArithmeticFusedSymbolicSortedEdge.link.
Local Abbreviation path:=ArithmeticFusedSymbolicSortedGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSortedGraph.vertex. Local Abbreviation lim:=ArithmeticFusedSymbolicSortedGraph.ceiling.
Local Abbreviation val:=(ArithmeticFusedSymbolicVectorClock.value 13). Local Abbreviation pred:=(ArithmeticFusedSymbolicVectorCode.predicate 13).
Local Abbreviation member:=ArithmeticFiniteComprehension.member. Local Abbreviation one:=ArithmeticFusedSymbolicSortedGraph.one.
Definition preserve G Q Z p A env:=forall J f c s v a b,mv G J f->derives J (state (rename_parameters f Q)(rename_parameters f Z)(ren f p)s)->
 derives J (state (rename_parameters f Q)(rename_parameters f Z)(ren f p)v)->derives J (edge c (rename_parameters f Q)s v a b)->
 derives J (val A (ren f env)s)->derives J (val A (ren f env)v).
Lemma val_comp A env s f g:val A (ren g(ren f env))s=val A (ren (fun i=>g(f i))env)s.
Proof. apply ArithmeticFusedSymbolicVectorClock.value_ext;[intro j;apply ArithmeticEquality.rename_term_comp|reflexivity]. Qed.
Definition lift G Q Z p A env J f (m:mv G J f)(method:preserve G Q Z p A env):preserve J (rename_parameters f Q)(rename_parameters f Z)(ren f p)A(ren f env).
Proof. intros K g c s v a b go old new ed base;rewrite ArithmeticFusedSymbolicSortedTerminals.state_comp in old,new;rewrite ArithmeticCapturedBetaEndpoint.model_comp in ed;
 rewrite val_comp in base|-*;exact (method K (fun i=>g(f i))c s v a b (ArithmeticSourceStageSelection.compose _ _ _ _ _ m go) old new ed base). Defined.
Definition introduce G c Q Z p U (go:forall J f s v a b,mv G J f->derives J (state (rename_parameters f Q)(rename_parameters f Z)(ren f p)s)->
 derives J (state (rename_parameters f Q)(rename_parameters f Z)(ren f p)v)->derives J (edge c (rename_parameters f Q)s v a b)->
 derives J (member (rn f U)(vertex s))->derives J (member(rn f U)(vertex v))):derives G (one c Q Z p U).
Proof. unfold one;apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro;set(f:=fun j=>28+j).
 match goal with |-derives ?J _=>assert(m:mv G J f) by (intros F d;do 4 apply under;apply ArithmeticBoundedQuantifierBlocks.push;exact d) end.
 eapply (go _ f (fun i=>Var(2+i))(fun i=>Var(15+i))(Var 0)(Var 1)m);[do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Definition closed G c Q Z p U A env (table:derives G (ArithmeticFiniteSets.realizes (pred (bound Q Z p)A env)U(Succ(lim Q Z p))))
 (method:preserve G Q Z p A env):derives G (one c Q Z p U).
Proof. apply introduce;intros J f s v a b m old new edge0 mem;pose proof (m _ table) as tt;
 rewrite ArithmeticFiniteSetActions.realizes_rename,ArithmeticFusedSymbolicVectorCode.ren_pred,ArithmeticFusedSymbolicSortedSite.bound_ren in tt.
 unfold lim in tt;cbn [rename_term] in tt;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticFusedSymbolicSortedSite.bound_ren in tt.
 pose (before:=ArithmeticFusedSymbolicSortedReach.vertex_bound _ _ _ _ _ old). pose (after:=ArithmeticFusedSymbolicSortedReach.vertex_bound _ _ _ _ _ new).
 pose (prior:=ArithmeticFusedSymbolicVectorCode.get J 13 _ A _ _ _ s tt before mem).
 exact (ArithmeticFusedSymbolicVectorCode.put J 13 _ A _ _ _ v tt after (ArithmeticFusedSymbolicSortedSite.fit _ _ _ _ _ new)(method J f c s v a b m old new edge0 prior)).
Qed.
Definition travel G Q Z p root s A env (bounded0:bounded A)(ss:derives G (state Q Z p root))(start:derives G (val A env root))
 (history:derives G (path Q Z p (vertex root)s))(method:preserve G Q Z p A env):derives G (val A env s).
Proof.
 eapply (ArithmeticFusedSymbolicVectorCode.unpack G 13 (bound Q Z p)A env s);change (derives G (ArithmeticFusedSymbolicVectorCode.test 13 (bound Q Z p) A env (vertex s))).
 rewrite <-ArithmeticFusedSymbolicVectorCode.inst_pred.
 eapply ArithmeticFusedPathClosure.induction;[apply ArithmeticFusedSymbolicVectorCode.bounded_test;exact bounded0|exact history| |].
 - rewrite ArithmeticFusedSymbolicVectorCode.inst_pred;eapply ArithmeticFusedSymbolicVectorCode.pack;[exact (ArithmeticFusedSymbolicSortedSite.fit _ _ _ _ _ ss)|exact start].
 - intros J f m U tt;rewrite ArithmeticFusedSymbolicSortedGraph.guard_ren,ArithmeticFusedSymbolicSortedGraph.guard_inst.
   rewrite ArithmeticFusedSymbolicVectorCode.ren_pred,ArithmeticFusedSymbolicSortedSite.bound_ren in tt.
   unfold lim in tt;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticFusedSymbolicSortedSite.bound_ren in tt.
   apply and_intro;apply (closed _ _ _ _ _ _ A (ren f env)tt (lift _ _ _ _ _ _ _ _ m method)).
Qed.
End ArithmeticFusedSymbolicSortedPathInvariant.
Print Assumptions ArithmeticFusedSymbolicSortedPathInvariant.travel.
