(** At an actual product terminal, both ways forward expose strict original
    child typings and both child sweep scripts before requiring the two
    target formations at the literal contexts. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses
 ArithmeticFusedSymbolicProductReturn ArithmeticFusedSymbolicProductSelection ArithmeticFusedSymbolicProductSource ArithmeticFusedSymbolicRecursiveBinder
 ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicLambdaReturn ArithmeticParallelPassObservation.
Module ArithmeticFusedSymbolicProductTerminal.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation state:=ArithmeticFusedSymbolicSite.state.
Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation fields:=ArithmeticFusedSymbolicProductSource.fields.
Local Abbreviation kids:=ArithmeticFusedSymbolicRecursiveBinder.children. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Definition formations G Q Z p (s:nat->term)D A B:=forall J f j a av b bv c cv v L K,mv G J f->
 derives J (Eq (rn f(s 15))(Succ j))->
 derives J (fields (rename_parameters f Q)j(Succ(rn f(s 0)))(rn f(s 1))(rn f A)(rn f B)(rn f(s 5))a av b bv c cv)->
 derives J (kids (rename_parameters f Q)(ren f p)false (rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f A)(rn f B)(rn f(s 6))(rn f(s 7))(rn f(s 8))(rn f(s 12))v L K)->
 derives J (And (ty (rename_parameters f Z)(rn f(s 0))(rn f D)(v 5)(srt a))
 (ty (rename_parameters f Z)(Succ(rn f(s 0)))(xt(rn f D)(v 5))(v 6)(srt b))).
Definition at_site G Q Z p q s D A B (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))
 (mp:derives G (ArithmeticParallelPassObservation.frame p))(st:derives G (state Q p q s))(w:derives G (win (normal_bound Q)(s 1)D))
 (shape:derives G (Eq (s 4)(pi A B)))(go:formations G Q Z p s D A B):derives G (ty Z (s 0)D(s 8)(s 11)).
Proof.
 eapply ArithmeticFusedSymbolicProductSelection.at_site;[exact mq|exact mp|exact st|exact shape|].
 intros J f j a av b bv c cv v L K m eq source ops;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose (child:=go J f j a av b bv c cv v L K m eq source ops).
 eapply (ArithmeticFusedSymbolicProductReturn.typed J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(ren f s)(rn f D)(rn f A)(rn f B)j a av b bv c cv v L K).
 - rewrite <-conditions_rename;apply m;exact mq.
 - rewrite <-conditions_rename;apply m;exact mz.
 - rewrite <-ArithmeticTypedSourceTransfer.includes_rename;apply m;exact incl.
 - rewrite <-ArithmeticFusedSymbolicLambdaReturn.price_ren;apply m;exact pay.
 - rewrite <-ArithmeticFusedSymbolicSite.state_ren;apply m;exact st.
 - pose proof (m _ w) as ww;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren in ww;exact ww.
 - exact source.
 - exact ops.
 - exact (and_left _ _ _ child).
 - exact (and_right _ _ _ child).
Qed.
End ArithmeticFusedSymbolicProductTerminal.
Print Assumptions ArithmeticFusedSymbolicProductTerminal.at_site.
