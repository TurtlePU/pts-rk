(** A bounded retained site with a literal lambda always has an actual
    bounded successor. Its source clock cannot be zero. The same ambient
    model, two observers and spending limit are used on both sides. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteBounds ArithmeticFusedSymbolicSiteStep
 ArithmeticFusedSymbolicFixedDescent ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedSymbolicRecursivePair ArithmeticParallelPassObservation
 ArithmeticNormalHistoryTraversal ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypingRowDescent ArithmeticCallBounds.
Module ArithmeticFusedSymbolicSiteSuccessor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source. Local Abbreviation state:=ArithmeticFusedSymbolicSite.state.
Local Abbreviation lim:=ArithmeticFusedSymbolicSiteBounds.limit. Local Abbreviation step:=ArithmeticFusedSymbolicSiteStep.step.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Definition clock G Q i j n D t T (e:derives G (Eq i j))(s:derives G (src Q i n D t T)):derives G (src Q j n D t T).
Proof. pose proof (eq_subst G i j (src (rename_parameters S Q)(Var 0)(shift_term n)(shift_term D)(shift_term t)(shift_term T))) as h;
 unfold inst in h;rewrite !ArithmeticFusedSymbolicSite.src_sub,!parameters_inst,!ArithmeticEquality.instantiate_shift_term in h;exact (h e s). Defined.
Definition slots (s:nat->term) j b A B db (p q:nat->term) L C i:=nth i
 [Succ(s 0);xt(s 1)A;Succ(s 2);p 0;b;B;p 2;p 4;p 6;q 2;q 4;q 6;s 12;L;C;j;db;p 5] Zero.
Definition at_clock G Q left right s stamp ann b (model:derives G (conditions Q))(ll:derives G (frm left))(rr:derives G (frm right))
 (site:derives G (state Q left right s))(ix:derives G (Eq (s 15)(Succ stamp)))(literal:derives G (Eq (s 4)(lam ann b))):
 derives G (step Q left right s ann).
Proof.
 pose (old:=and_left _ _ _ (and_right _ _ _ site)).
 pose (source:=clock _ _ _ _ _ _ _ _ ix old).
 pose (run:=ArithmeticFusedSymbolicSite.run _ _ _ _ _ ll rr site).
 assert (fit:derives G (Le (Succ stamp)(ArithmeticTypingRowDescent.carrier Q))) by (eapply left_equality;[exact ix|exact (and_left _ _ _ site)]).
 eapply (ArithmeticFusedSymbolicFixedDescent.descent G Q left right stamp (s 0)(s 1)(s 2)(s 3)(s 4)(s 5)ann b(s 6)(s 7)(s 8)(s 9)(s 10)(s 11)(s 12)(s 13)(s 14));
 [exact model|exact fit|exact source|exact run|exact literal|].
 intros J f A B db p q H K m ty fork;rewrite ArithmeticFusedSymbolicSiteStep.step_ren.
 pose (v:=slots (ren f s)(rn f stamp)(rn f b) A B db p q H K).
 eapply (ArithmeticFusedSymbolicSiteStep.witness J (rename_parameters f Q)(ren f left)(ren f right)(ren f s)(rn f ann)v).
 - apply and_intro.
   + apply ArithmeticFusedSymbolicSite.pack;[apply ArithmeticCallBounds.forget_successor;exact (m _ fit)|field ty|field ty|field fork].
   + pose (ea:=and_left _ _ _ ty).
     assert (eA:derives J (Eq A (rn f ann))) by (apply symmetry;exact ea).
     assert (ep:derives J (Eq (p 5)(q 5))) by field fork.
     assert (ez:derives J (Eq (rn f(s 11))(pi(q 5)(q 6)))) by field fork.
     assert (sT:derives J (Eq (rn f(s 5))(pi A B))) by field ty.
     pose proof (m _ literal) as lit;cbn [rename_formula] in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
     unfold ArithmeticFusedSymbolicSiteStep.link,v,slots;cbn [nth];unfold ren.
     repeat first [exact lit|apply eq_reflexivity|field fork|apply and_intro];first
     [eapply transitivity;[exact sT|apply ArithmeticBinaryConstructors.binary_equal;[exact eA|apply eq_reflexivity]]|
      eapply transitivity;[exact ez|apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact ep|apply eq_reflexivity]]|
      apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact eA]|
      apply symmetry;exact (m _ ix)].
 - assert (rv:derives J (Eq (rn f(s 8))(lam(p 5)(p 6)))) by field fork.
   eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.first_bound|].
   eapply left_equality;[exact rv|].
   pose proof (m _ site) as old0;rewrite ArithmeticFusedSymbolicSite.state_ren in old0.
   exact (ArithmeticFusedSymbolicSiteBounds.field _ _ _ _ _ old0 8 ltac:(lia)).
Qed.
Definition at_site G Q left right s ann b (model:derives G (conditions Q))(ll:derives G (frm left))(rr:derives G (frm right))
 (site:derives G (state Q left right s))(literal:derives G (Eq (s 4)(lam ann b))):derives G (step Q left right s ann).
Proof.
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G (s 15))| |].
 - apply false_elim. eapply ArithmeticFusedSymbolicRecursiveTyping.empty.
   eapply clock;[apply here|apply under;exact (and_left _ _ _ (and_right _ _ _ site))].
 - eapply ex_elim;[apply here|]. unfold shift_formula;rewrite ArithmeticFusedSymbolicSiteStep.step_ren.
   eapply (at_clock _ (rename_parameters S Q)(ren S left)(ren S right)(ren S s)(Var 0)(rn S ann)(rn S b)).
   + rewrite <-conditions_rename;apply under,renaming,under;exact model.
   + rewrite <-ArithmeticParallelPassObservation.frame_rename;apply under,renaming,under;exact ll.
   + rewrite <-ArithmeticParallelPassObservation.frame_rename;apply under,renaming,under;exact rr.
   + rewrite <-ArithmeticFusedSymbolicSite.state_ren;apply under,renaming,under;exact site.
   + eapply and_right;apply here.
   + unfold ren;rewrite <-ArithmeticBinaryConstructors.binary_rename;match goal with |-derives ?J _=>change (derives J (rename_formula S (Eq (s 4)(lam ann b)))) end;apply under,renaming,under;exact literal.
Qed.
End ArithmeticFusedSymbolicSiteSuccessor.
Print Assumptions ArithmeticFusedSymbolicSiteSuccessor.at_site.
