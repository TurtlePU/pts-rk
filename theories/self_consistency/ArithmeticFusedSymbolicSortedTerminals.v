(** Only a variable or application at a named reachable sorted site
    requires a terminal method. All changes of arithmetic context preserve
    the target context and the original reachability predicate. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicSortedGraph ArithmeticFusedSymbolicSite ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticParallelPassObservation ArithmeticCapturedBetaEndpoint.
Module ArithmeticFusedSymbolicSortedTerminals.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation state:=ArithmeticFusedSymbolicSortedSite.state. Local Abbreviation result:=ArithmeticFusedSymbolicSortedSite.result.
Local Abbreviation path:=ArithmeticFusedSymbolicSortedGraph.path. Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp).
Lemma state_comp Q Z p f g s:state (rename_parameters g(rename_parameters f Q))(rename_parameters g(rename_parameters f Z))(ren g(ren f p))s=
 state (rename_parameters (fun i=>g(f i))Q)(rename_parameters (fun i=>g(f i))Z)(ren (fun i=>g(f i))p)s.
Proof. unfold state,ArithmeticFusedSymbolicSite.receipt,ren;rewrite !ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Lemma path_ext Q Z p q root s (e0:p 0=q 0)(e5:p 5=q 5):path Q Z p root s=path Q Z q root s.
Proof. unfold path,ArithmeticFusedSymbolicSortedGraph.ceiling,ArithmeticFusedSymbolicSortedGraph.guard,ArithmeticFusedSymbolicSortedSite.bound,ArithmeticFusedSymbolicSortedSite.charges;
 rewrite e0;f_equal;apply ArithmeticFusedSymbolicSortedGraph.closed_ext;unfold ren;first [rewrite e0|rewrite e5];reflexivity. Qed.
Lemma path_comp Q Z p root f g s:path (rename_parameters g(rename_parameters f Q))(rename_parameters g(rename_parameters f Z))(ren g(ren f p))(rn g(rn f root))s=
 path (rename_parameters (fun i=>g(f i))Q)(rename_parameters (fun i=>g(f i))Z)(ren (fun i=>g(f i))p)(rn (fun i=>g(f i))root)s.
Proof. rewrite !ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticEquality.rename_term_comp;apply path_ext;apply ArithmeticEquality.rename_term_comp. Qed.
Record cases G Q Z p root:=Cases{
 variable:forall J f s a,mv G J f->derives J (state (rename_parameters f Q)(rename_parameters f Z)(ren f p)s)->
 derives J (path (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f root)s)->derives J (Eq(s 5)(var a))->derives J (result (rename_parameters f Z)s);
 application:forall J f s a b,mv G J f->derives J (state (rename_parameters f Q)(rename_parameters f Z)(ren f p)s)->
 derives J (path (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f root)s)->derives J (Eq(s 5)(app a b))->derives J (result (rename_parameters f Z)s)}.
Definition lift G Q Z p root J f (m:mv G J f)(base:cases G Q Z p root):cases J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f root).
Proof. destruct base as [v a];constructor.
 - intros K g s name move ss path0 shape;rewrite state_comp in ss;rewrite path_comp in path0;rewrite ArithmeticCapturedBetaEndpoint.model_comp.
   exact (v K (fun i=>g(f i))s name (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) ss path0 shape).
 - intros K g s b c move ss path0 shape;rewrite state_comp in ss;rewrite path_comp in path0;rewrite ArithmeticCapturedBetaEndpoint.model_comp.
   exact (a K (fun i=>g(f i))s b c (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) ss path0 shape).
Defined.
End ArithmeticFusedSymbolicSortedTerminals.
Print Assumptions ArithmeticFusedSymbolicSortedTerminals.lift.
