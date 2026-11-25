(** Bounded source-clock induction through an entire sorted product
    subtree. Target context formation enforces the domain-first order
    of the two recursive calls. The remaining terminals must belong
    to the root's finite reachability closure. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypedHeadCases ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation
 ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicSortedGraph ArithmeticFusedSymbolicSortedTerminals ArithmeticFusedSymbolicSortedMotive ArithmeticFusedSymbolicSortedLeaves
 ArithmeticFusedSymbolicSortedFork ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicProductSelection ArithmeticFusedSymbolicSiteSuccessor ArithmeticFusedSymbolicRecursiveTyping
 ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicRecursiveBinder ArithmeticTypingRowDescent.
Module ArithmeticFusedSymbolicSortedInduction.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation state:=ArithmeticFusedSymbolicSortedSite.state. Local Abbreviation result:=ArithmeticFusedSymbolicSortedSite.result. Local Abbreviation bound:=ArithmeticFusedSymbolicSortedSite.bound.
Local Abbreviation path:=ArithmeticFusedSymbolicSortedGraph.path. Local Abbreviation cases:=ArithmeticFusedSymbolicSortedTerminals.cases.
Local Abbreviation template:=ArithmeticFusedSymbolicSortedMotive.template. Local Abbreviation env:=ArithmeticFusedSymbolicSortedMotive.env.
Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort). Local Abbreviation cell:=ArithmeticFusedSymbolicRecursiveBinder.cell.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Definition row Q Z p root i:=ArithmeticFusedSymbolicVectorClock.row 12 (bound Q Z p) template (env Q Z p root)i.
Lemma row_ren Q Z p root i f:rename_formula f (row Q Z p root i)=row (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f root)(rn f i).
Proof. unfold row;rewrite ArithmeticFusedSymbolicVectorClock.row_ren,ArithmeticFusedSymbolicSortedSite.bound_ren;apply ArithmeticFusedSymbolicVectorClock.row_ext,ArithmeticFusedSymbolicSortedMotive.env_ren. Qed.
Definition use G Q Z p root i s (ih:derives G (row Q Z p root i))(stamp:derives G (Eq(s 0)i))(ss:derives G (state Q Z p s))(hit:derives G (path Q Z p root s)):
 derives G (result Z s).
Proof. pose proof (ArithmeticFusedSymbolicVectorClock.use G 12 _ template _ i s ih stamp (ArithmeticFusedSymbolicSortedSite.fit G Q Z p s ss)) as valid;
 rewrite ArithmeticFusedSymbolicSortedMotive.evaluate in valid;exact (imp_elim _ _ _ (imp_elim _ _ _ valid ss) hit). Qed.
Definition product G Q Z p root s i A B (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))(fp:derives G (frame p))
 (ih:derives G (row Q Z p root i))(stamp:derives G (Eq(s 0)(Succ i)))(ss:derives G (state Q Z p s))(hit:derives G (path Q Z p root s))(shape:derives G (Eq(s 5)(pi A B))):
 derives G (result Z s).
Proof.
 assert (room:derives G (Le (Succ i)(low Q))) by (eapply left_equality;[exact stamp|exact (and_left _ _ _ ss)]).
 pose (source:=ArithmeticFusedSymbolicSiteSuccessor.clock _ _ _ _ _ _ _ _ stamp (and_left _ _ _ (and_right _ _ _ ss))).
 assert (op:derives G (cell Q p (s 1)(s 3)(s 4)(s 5)(s 7)(s 8)(s 9)(s 10)(s 11))) by (apply and_intro;[exact fp|eapply and_left;do 2 eapply and_right;exact ss]).
 eapply (ArithmeticFusedSymbolicProductSelection.descend G Q p i (s 1)(s 2)(s 3)(s 4)(s 5)(srt(s 6))A B(s 7)(s 8)(s 9)(s 10)(s 11)_ mq room source shape op).
 intros J f a av b bv c cv v L K m fields ops;rewrite ArithmeticFusedSymbolicSortedSite.result_ren.
 pose proof (m _ ss) as old;rewrite ArithmeticFusedSymbolicSortedSite.state_ren in old. pose proof (m _ hit) as prev;rewrite ArithmeticFusedSymbolicSortedGraph.path_ren in prev.
 pose proof (m _ shape) as lit;cbn [rename_formula] in lit;rewrite ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.binary_rename in lit.
 rewrite ArithmeticArgumentPruning.ArithmeticArgumentPruning.unary_rename in fields.
 eapply (ArithmeticFusedSymbolicSortedFork.apply_children J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f s)(rn f root)(rn f i)(rn f A)(rn f B)a av b bv c cv v L K).
 - rewrite <-conditions_rename;apply m;exact mq.
 - rewrite <-conditions_rename;apply m;exact mz.
 - rewrite <-ArithmeticTypedSourceTransfer.includes_rename;apply m;exact incl.
 - rewrite <-ArithmeticFusedSymbolicLambdaReturn.price_ren;apply m;exact pay.
 - exact old.
 - exact prev.
 - exact (m _ stamp).
 - exact lit.
 - exact fields.
 - exact ops.
 - intros child step site path0;pose proof (m _ ih) as earlier;rewrite row_ren in earlier;eapply use;[exact earlier|exact step|exact site|exact path0].
Qed.
Definition dispatch G Q Z p root s i (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))(fp:derives G (frame p))
 (base:cases G Q Z p root)(ih:derives G (row Q Z p root i))(stamp:derives G (Eq(s 0)(Succ i)))(ss:derives G (state Q Z p s))(hit:derives G (path Q Z p root s)):
 derives G (result Z s).
Proof.
 eapply ArithmeticTypedHeadCases.cases;[exact mq|exact (ArithmeticFusedSymbolicSortedLeaves.source _ _ _ _ _ ss)| |].
 - intros J f variable a m shape;rewrite ArithmeticFusedSymbolicSortedSite.result_ren.
   pose proof (m _ ss) as site;rewrite ArithmeticFusedSymbolicSortedSite.state_ren in site. pose proof (m _ hit) as prev;rewrite ArithmeticFusedSymbolicSortedGraph.path_ren in prev.
   destruct variable.
   + exact (ArithmeticFusedSymbolicSortedTerminals.variable _ _ _ _ _ base J f (ren f s)a m site prev shape).
   + eapply (ArithmeticFusedSymbolicSortedLeaves.sort J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f s)a);
     [rewrite <-conditions_rename;apply m;exact mq|rewrite <-conditions_rename;apply m;exact mz|rewrite <-ArithmeticFusedSymbolicLambdaReturn.price_ren;apply m;exact pay|exact site|exact shape].
 - intros J f node A B m shape;rewrite ArithmeticFusedSymbolicSortedSite.result_ren.
   pose proof (m _ ss) as site;rewrite ArithmeticFusedSymbolicSortedSite.state_ren in site. pose proof (m _ hit) as prev;rewrite ArithmeticFusedSymbolicSortedGraph.path_ren in prev.
   pose proof (m _ mq) as mm;rewrite conditions_rename in mm;destruct node.
   + eapply (product J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f root)(ren f s)(rn f i) A B);
     [exact mm|rewrite <-conditions_rename;apply m;exact mz|rewrite <-ArithmeticTypedSourceTransfer.includes_rename;apply m;exact incl|rewrite <-ArithmeticFusedSymbolicLambdaReturn.price_ren;apply m;exact pay|
     rewrite <-ArithmeticParallelPassObservation.frame_rename;apply m;exact fp|rewrite <-row_ren;apply m;exact ih|exact (m _ stamp)|exact site|exact prev|exact shape].
   + apply false_elim;exact (ArithmeticFusedSymbolicSortedLeaves.lambda _ _ _ _ _ _ _ mm site shape).
   + exact (ArithmeticFusedSymbolicSortedTerminals.application _ _ _ _ _ base J f (ren f s)A B m site prev shape).
Qed.
Definition zero G Q Z p root:derives G (row Q Z p root Zero).
Proof. apply ArithmeticFusedSymbolicVectorClock.intro;intros J f s m fit stamp;rewrite ArithmeticFusedSymbolicSortedMotive.moved;apply imp_intro,imp_intro,false_elim;
 eapply ArithmeticFusedSymbolicRecursiveTyping.empty;eapply ArithmeticFusedSymbolicSiteSuccessor.clock;[apply under,under;exact stamp|eapply and_left;eapply and_right;apply under,here]. Qed.
Definition step G Q Z p root i (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))(fp:derives G (frame p))
 (base:cases G Q Z p root)(ih:derives G (row Q Z p root i)):derives G (row Q Z p root (Succ i)).
Proof.
 apply ArithmeticFusedSymbolicVectorClock.intro;intros J f s m fit stamp;rewrite ArithmeticFusedSymbolicSortedMotive.moved;apply imp_intro,imp_intro.
 match goal with |-derives ?J1 _=>assert (lift:mv G J1 f) by (intros F d;apply under,under,m;exact d) end.
 eapply dispatch;[rewrite <-conditions_rename;apply lift;exact mq|rewrite <-conditions_rename;apply lift;exact mz|rewrite <-ArithmeticTypedSourceTransfer.includes_rename;apply lift;exact incl|
 rewrite <-ArithmeticFusedSymbolicLambdaReturn.price_ren;apply lift;exact pay|rewrite <-ArithmeticParallelPassObservation.frame_rename;apply lift;exact fp|
 exact (ArithmeticFusedSymbolicSortedTerminals.lift _ _ _ _ _ _ _ lift base)|rewrite <-row_ren;apply lift;exact ih|apply under,under;exact stamp|apply under,here|apply here].
Qed.
Definition subtree G Q Z p root s (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))(fp:derives G (frame p))
 (base:cases G Q Z p root)(ss:derives G (state Q Z p s))(hit:derives G (path Q Z p root s)):derives G (result Z s).
Proof.
 assert (all:derives G (All(ArithmeticFusedSymbolicVectorClock.predicate 12 (bound Q Z p) template (env Q Z p root)))).
 { eapply ArithmeticFusedSymbolicVectorClock.all;[apply ArithmeticFusedSymbolicSortedMotive.template_bounded|apply zero|].
   intros J f i m prev;rewrite ArithmeticFusedSymbolicSortedSite.bound_ren in prev|-*.
   assert (earlier:derives J (row (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f root)i)).
   { unfold row;erewrite <-ArithmeticFusedSymbolicVectorClock.row_ext;[exact prev|apply ArithmeticFusedSymbolicSortedMotive.env_ren]. }
   erewrite ArithmeticFusedSymbolicVectorClock.row_ext;[|apply ArithmeticFusedSymbolicSortedMotive.env_ren].
   eapply step;[rewrite <-conditions_rename;apply m;exact mq|rewrite <-conditions_rename;apply m;exact mz|rewrite <-ArithmeticTypedSourceTransfer.includes_rename;apply m;exact incl|
   rewrite <-ArithmeticFusedSymbolicLambdaReturn.price_ren;apply m;exact pay|rewrite <-ArithmeticParallelPassObservation.frame_rename;apply m;exact fp|
   exact (ArithmeticFusedSymbolicSortedTerminals.lift _ _ _ _ _ _ _ m base)|exact earlier]. }
 pose proof (all_elim G _ (s 0) all) as prior;rewrite ArithmeticFusedSymbolicVectorClock.inst_row in prior.
 eapply use;[exact prior|apply eq_reflexivity|exact ss|exact hit].
Qed.
End ArithmeticFusedSymbolicSortedInduction.
Print Assumptions ArithmeticFusedSymbolicSortedInduction.subtree.
