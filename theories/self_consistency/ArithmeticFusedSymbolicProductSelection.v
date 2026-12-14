(** Synchronize the two actual predecessor typings with the corresponding
    projected ReadN scripts and both greedy histories from the source
    product. Only the classifier of each child is a sort. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicProductSource ArithmeticFusedSymbolicRecursivePair ArithmeticFusedSymbolicFixedDescent ArithmeticFusedSymbolicFixedCell
 ArithmeticFusedSymbolicRecursiveBinder ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteSuccessor ArithmeticFusedSymbolicRecursiveTyping ArithmeticCapturedBetaEndpoint
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticNormalHistoryTraversal ArithmeticDomainSyntax ArithmeticParallelPassObservation ArithmeticBinaryConstructors
 ArithmeticTypingRowDescent.
Module ArithmeticFusedSymbolicProductSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation fields:=ArithmeticFusedSymbolicProductSource.fields. Local Abbreviation children:=ArithmeticFusedSymbolicRecursiveBinder.children.
Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation cell:=ArithmeticFusedSymbolicRecursiveBinder.cell. Local Abbreviation pi:=(binary TPi). Local Abbreviation state:=ArithmeticFusedSymbolicSite.state.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Definition descend G Q p j n D k U t T A B x h z rounds H X (mq:derives G (conditions Q))(fit:derives G (Le (Succ j)(low Q)))
 (old:derives G (src Q (Succ j)(Succ n)D t T))(head:derives G (Eq t(pi A B)))(op:derives G (cell Q p n k U t x h z rounds H))
 (use:forall J f a av b bv c cv v L K,mv G J f->
 derives J (fields (rename_parameters f Q)(rn f j)(Succ(rn f n))(rn f D)(rn f A)(rn f B)(rn f T)a av b bv c cv)->
 derives J (children (rename_parameters f Q)(ren f p)false (rn f n)(rn f k)(rn f U)(rn f A)(rn f B)(rn f x)(rn f h)(rn f z)(rn f rounds)v L K)->
 derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticFusedSymbolicProductSource.descend;[exact mq|exact fit|exact old|exact head|]. intros J f a av b bv c cv m source.
 pose proof (m _ mq) as mm;rewrite conditions_rename in mm. pose proof (m _ op) as run;rewrite ArithmeticFusedSymbolicRecursiveBinder.cell_ren in run.
 pose proof (m _ head) as lit;cbn [rename_formula] in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 eapply (ArithmeticFusedSymbolicFixedCell.descend J (rename_parameters f Q)(ren f p) false _ _ _ _ (rn f A)(rn f B) _ _ _ _ _ _ mm run lit).
 intros K g v L P move ops;pose proof (move _ source) as ss;rewrite ArithmeticFusedSymbolicProductSource.fields_ren,ArithmeticCapturedBetaEndpoint.model_comp in ss.
 cbn [rename_term] in ss;repeat rewrite ArithmeticEquality.rename_term_comp in ss.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticFusedSymbolicFixedDescent.children_comp in ops;repeat rewrite ArithmeticEquality.rename_term_comp in ops;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 exact (use K (fun i=>g(f i))(rn g a)(rn g av)(rn g b)(rn g bv)(rn g c)(rn g cv)v L P (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) ss ops).
Qed.
Definition given G Q p (s:nat->term) A B X:=forall J f j a av b bv c cv v L K,mv G J f->
 derives J (Eq (rn f(s 15))(Succ j))->
 derives J (fields (rename_parameters f Q)j(Succ(rn f(s 0)))(rn f(s 1))(rn f A)(rn f B)(rn f(s 5))a av b bv c cv)->
 derives J (children (rename_parameters f Q)(ren f p)false (rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f A)(rn f B)(rn f(s 6))(rn f(s 7))(rn f(s 8))(rn f(s 12))v L K)->
 derives J (rename_formula f X).
Definition at_clock G Q p (s:nat->term)A B X j (mq:derives G (conditions Q))(fit:derives G (Le (Succ j)(low Q)))(eq:derives G (Eq (s 15)(Succ j)))
 (old:derives G (src Q (Succ j)(Succ(s 0))(s 1)(s 4)(s 5)))(head:derives G (Eq (s 4)(pi A B)))
 (op:derives G (cell Q p (s 0)(s 2)(s 3)(s 4)(s 6)(s 7)(s 8)(s 12)(s 13)))(use:given G Q p s A B X):derives G X.
Proof. eapply (descend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq fit old head op);intros J f a av b bv c cv v L K m source ops;eapply (use J f (rn f j)a av b bv c cv v L K m);[exact (m _ eq)|exact source|exact ops]. Qed.
Definition at_site G Q p q s A B X (mq:derives G (conditions Q))(mp:derives G (frame p))(site:derives G (state Q p q s))
 (head:derives G (Eq (s 4)(pi A B)))(use:given G Q p s A B X):derives G X.
Proof.
 pose (src0:=and_left _ _ _ (and_right _ _ _ site)).
 assert (op:derives G (cell Q p (s 0)(s 2)(s 3)(s 4)(s 6)(s 7)(s 8)(s 12)(s 13))) by (apply and_intro;[exact mp|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ site))))]).
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G (s 15))| |].
 - apply false_elim;eapply ArithmeticFusedSymbolicRecursiveTyping.empty;eapply ArithmeticFusedSymbolicSiteSuccessor.clock;[apply here|apply under;exact src0].
 - eapply ex_elim;[apply here|]. unfold shift_formula.
   match goal with |-derives (?H::?C) _=>pose (J:=H::C);assert (m:mv G J S) by (intros F d;apply under,renaming,under;exact d) end.
   assert (eq:derives J (Eq(rn S(s 15))(Succ(Var 0)))) by (eapply and_right;apply here).
   pose (P:=rename_parameters S Q). pose (s1:=ren S s).
   eapply (at_clock J P (ren S p)s1 (rn S A)(rn S B)_ (Var 0)).
   + pose proof (m _ mq) as mm;rewrite conditions_rename in mm;exact mm.
   + eapply left_equality;[exact eq|exact (m _ (and_left _ _ _ site))].
   + exact eq.
   + pose proof (m _ src0) as sh;rewrite ArithmeticFusedSymbolicRecursiveTyping.source_ren in sh;eapply ArithmeticFusedSymbolicSiteSuccessor.clock;[exact eq|exact sh].
   + pose proof (m _ head) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
   + pose proof (m _ op) as ops;rewrite ArithmeticFusedSymbolicRecursiveBinder.cell_ren in ops;exact ops.
   + intros K g j a av b bv c cv v L H move stamp children1 ops.
     unfold P in children1,ops;rewrite ArithmeticCapturedBetaEndpoint.model_comp in children1,ops.
     rewrite ArithmeticFusedSymbolicFixedDescent.children_comp in ops;unfold s1,ren in stamp,children1,ops;repeat rewrite ArithmeticEquality.rename_term_comp in stamp;repeat rewrite ArithmeticEquality.rename_term_comp in children1;repeat rewrite ArithmeticEquality.rename_term_comp in ops.
     rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (use K (fun i=>g(S i))j a av b bv c cv v L H (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move));[exact stamp|exact children1|exact ops].
Qed.
End ArithmeticFusedSymbolicProductSelection.
Print Assumptions ArithmeticFusedSymbolicProductSelection.at_site.
