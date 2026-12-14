(** The bounded source-clock motive for a sorted subtree is the literal
    formation at its own target context whenever the site is reachable. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup
 ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicSortedGraph ArithmeticFusedSymbolicSortedSite ArithmeticParallelPassObservation.
Module ArithmeticFusedSymbolicSortedMotive.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation state:=ArithmeticFusedSymbolicSortedSite.state. Local Abbreviation path:=ArithmeticFusedSymbolicSortedGraph.path. Local Abbreviation result:=ArithmeticFusedSymbolicSortedSite.result.
Local Abbreviation value:=(ArithmeticFusedSymbolicVectorClock.value 13).
Definition test Q Z p root s:=Imp (state Q Z p s)(Imp (path Q Z p root s)(result Z s)).
Definition obs (a b:term)(i:nat):=match i with 0=>a|_=>b end.
Definition template:=test (HereditaryNormalParameters (Var 13)(Var 14)(Var 15)(Var 16)(Var 17)(Var 18)(Var 19)(Var 20))
 (HereditaryNormalParameters (Var 21)(Var 22)(Var 23)(Var 24)(Var 25)(Var 26)(Var 27)(Var 28))(obs (Var 29)(Var 30))(Var 31)Var.
Definition env Q Z (p:nat->term) root (i:nat):=nth i [syntax_bound Q;normal_bound Q;worker_bound Q;entry_bound Q;syntax_table Q;normal_table Q;worker_table Q;entry_table Q;
 syntax_bound Z;normal_bound Z;worker_bound Z;entry_bound Z;syntax_table Z;normal_table Z;worker_table Z;entry_table Z;p 0;p 5;root] Zero.
Lemma test_ren Q Z p root s f:rename_formula f (test Q Z p root s)=test (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f root)(ren f s).
Proof. unfold test;cbn [rename_formula];rewrite ArithmeticFusedSymbolicSortedSite.state_ren,ArithmeticFusedSymbolicSortedGraph.path_ren,ArithmeticFusedSymbolicSortedSite.result_ren;reflexivity. Qed.
Lemma test_sub Q Z p root s f:subst_formula f (test Q Z p root s)=test (subst_parameters f Q)(subst_parameters f Z)(sub f p)(subst_term f root)(sub f s).
Proof. unfold test;cbn [subst_formula];rewrite ArithmeticFusedSymbolicSortedSite.state_sub,ArithmeticFusedSymbolicSortedGraph.path_sub,ArithmeticFusedSymbolicSortedSite.result_sub;reflexivity. Qed.
Lemma template_bounded:bounded template.
Proof. unfold template,test;apply bounded_imp;[apply ArithmeticFusedSymbolicSortedSite.state_bounded|apply bounded_imp;[apply ArithmeticFusedSymbolicSortedGraph.path_bounded|apply ArithmeticFusedSymbolicSortedSite.result_bounded]]. Qed.
Lemma evaluate Q Z p root s:value template (env Q Z p root)s=test Q Z p root s.
Proof. unfold template,value;rewrite test_sub;destruct Q,Z;reflexivity. Qed.
Lemma env_ren Q Z p root f i:ren f(env Q Z p root)i=env (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f root)i.
Proof. unfold env,ren;do 20 (destruct i as [|i];[reflexivity|]);destruct i;reflexivity. Qed.
Lemma moved Q Z p root s f:value template (ren f(env Q Z p root))s=test (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f root)s.
Proof. rewrite <-evaluate;apply ArithmeticFusedSymbolicVectorClock.value_ext;[apply env_ren|reflexivity]. Qed.
End ArithmeticFusedSymbolicSortedMotive.
Print Assumptions ArithmeticFusedSymbolicSortedMotive.template_bounded.
