(** Every observed pass at a known node has two observed children. At an
    application their outputs determine either a rigid assembly or a literal
    original substitution at a lambda. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning
 ArithmeticHereditaryInversion ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation ArithmeticParallelPassNormal ArithmeticParallelPassViewSyntax.
Module ArithmeticParallelPassNodeView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticWorkerBodyParallelProgram.ArithmeticWorkerBodyParallelProgram
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Definition fixed_node G p q n a b v (M:derives G (frame p)) (S:derives G (same p n (binary (tag q) a b) v)):
 derives G (view p q n a b v).
Proof.
 pose proof (and_left _ _ _ S) as N;pose proof (and_right _ _ _ S) as E.
 eapply intro_view with (x:=a) (y:=b);apply and_intro;[apply ArithmeticParallelPassNormal.identity;exact (ArithmeticParallelPassNormal.first G p q n a b M N)|].
 apply and_intro;[apply ArithmeticParallelPassNormal.identity;exact (ArithmeticParallelPassNormal.second G p q n a b M N)|].
 destruct q;[apply symmetry;exact E|apply symmetry;exact E|].
 apply or_left,and_intro;[exact (ArithmeticParallelPassNormal.node_neutral G p n a b M N)|apply symmetry;exact E].
Defined.
Definition options q:=match q with PiNode=>[binder_rule TPi]|LamNode=>[binder_rule TLam]|AppNode=>
 [rigid_rule SortHead;rigid_rule VariableHead;rigid_rule ProductHead;rigid_rule ApplicationHead;beta_rule] end.
Definition plan q:ArithmeticRelativeArgumentPruning.plan Context 1 (tag q) structural (options q).
Proof. destruct q;unfold options,structural;ArithmeticHereditaryInversion.build_plan. Defined.
Definition transport_child G p k n x a y (K:derives G (Eq k n)) (E:derives G (Eq x a)) (H:derives G (actual p k x y)):derives G (obs p n a y).
Proof. apply or_right;eapply ArithmeticFactTransport.transport;[|exact H];split;[exact K|split;[exact E|split;[apply eq_reflexivity|exact tt]]]. Defined.
Definition wrap r G (p:nat->term) n t v B:=
 (branch r G (p 0) (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) (query n t v) B).
Definition binder_kind (l:bool):=if l then LamNode else PiNode.
Definition binder_case G p l n a b v:let q:=binder_kind l in wrap (binder_rule (tag q)) G p n (binary (tag q) a b) v (view p q n a b v).
Proof.
 cbv zeta;pose (q:=binder_kind l);pose (h:=tag q);unfold wrap,branch,raise;rewrite view_rename.
 match goal with |-derives ?K _=>
 let r:=constr:(binder_rule h) in let xs:=constr:([Var 0;binary h (Var 1) (Var 2);binary h (Var 3) (Var 4)]) in
 let ys:=constr:([n;binary h a b;v]) in
 let arg:=constr:(argument K r (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) Context xs ys) in
 let child:=constr:(recursive_premise K r (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) (query n (binary h a b) v)) in
 pose proof (arg 0 eq_refl (here _ _)) as en;pose proof (arg 1 eq_refl (here _ _)) as et;pose proof (arg 2 eq_refl (here _ _)) as ev;
 pose proof (child 0 Context [Var 0;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as X;
 pose proof (child 1 Context [Succ (Var 0);Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as Y end.
 cbn [nth] in et;unfold up in et;rewrite binary_rename in et.
 eapply intro_view with (x:=Var 3) (y:=Var 4);apply and_intro.
 - eapply transport_child;[exact en|eapply binary_first;exact et|exact X].
 - apply and_intro.
   + eapply transport_child;[destruct l;apply successor;exact en|eapply binary_second;exact et|exact Y].
   + destruct l;apply symmetry;exact ev.
Defined.
Definition rigid_case G p shape n a b v:wrap (rigid_rule shape) G p n (binary TApp a b) v (view p AppNode n a b v).
Proof.
 unfold wrap,branch,raise;rewrite view_rename. pose (F:=rigid shape (Var 4) (Var 5)).
 match goal with |-derives ?K _=>
 let r:=constr:(rigid_rule shape) in let xs:=constr:([Var 0;binary TApp (Var 1) (Var 2);binary TApp F (Var 3)]) in
 let ys:=constr:([n;binary TApp a b;v]) in
 let arg:=constr:(argument K r (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) Context xs ys) in
 let child:=constr:(recursive_premise K r (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) (query n (binary TApp a b) v)) in
 pose proof (arg 0 eq_refl (here _ _)) as en;pose proof (arg 1 eq_refl (here _ _)) as et;pose proof (arg 2 eq_refl (here _ _)) as ev;
 pose proof (child 0 Context [Var 0;Var 1;F] ltac:(destruct shape;cbn;lia) eq_refl (here _ _)) as X;
 pose proof (child 1 Context [Var 0;Var 2;Var 3] ltac:(destruct shape;cbn;lia) eq_refl (here _ _)) as Y end.
 cbn [nth] in et;unfold up in et;rewrite binary_rename in et.
 eapply intro_view with (x:=F) (y:=Var 3);apply and_intro;[eapply transport_child;[exact en|eapply binary_first;exact et|exact X]|].
 apply and_intro;[eapply transport_child;[exact en|eapply binary_second;exact et|exact Y]|].
 apply or_left,and_intro;[apply ArithmeticParallelPassNormal.rigid_neutral|apply symmetry;exact ev].
Defined.
Definition beta_case G p n a b v:wrap beta_rule G p n (binary TApp a b) v (view p AppNode n a b v).
Proof.
 unfold wrap,branch,raise;rewrite view_rename.
 pose (F:=binary TLam (Var 3) (Var 4)).
 match goal with |-derives ?K _=>
 let xs:=constr:([Var 0;binary TApp (Var 1) (Var 2);Var 6]) in let ys:=constr:([n;binary TApp a b;v]) in
 let arg:=constr:(argument K beta_rule (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) Context xs ys) in
 let child:=constr:(recursive_premise K beta_rule (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) (query n (binary TApp a b) v)) in
 pose proof (arg 0 eq_refl (here _ _)) as en;pose proof (arg 1 eq_refl (here _ _)) as et;pose proof (arg 2 eq_refl (here _ _)) as ev;
 pose proof (child 0 Context [Var 0;Var 1;F] ltac:(cbn;lia) eq_refl (here _ _)) as X;
 pose proof (child 1 Context [Var 0;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as Y;
 pose proof (external_premise K beta_rule (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) (query n (binary TApp a b) v)
 0 Substitute [Zero;Var 5;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as B end.
 cbn [nth] in et;unfold up in et;rewrite binary_rename in et.
 match goal with |-derives ?K _=>
 pose proof (transport_child K (ren (fun i=>7+i) p) (Var 0) (up 7 n) (Var 1) (up 7 a) F en (binary_first _ _ _ _ _ _ et) X) as HX end.
 eapply intro_view with (x:=F) (y:=Var 5);apply and_intro;[exact HX|apply and_intro].
 - eapply transport_child;[exact en|eapply binary_second;exact et|exact Y].
 - apply or_right;eapply intro_beta;[exact HX|apply eq_reflexivity|].
   eapply ArithmeticFactTransport.transport;[|exact B];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact ev|exact tt]]]].
Defined.
Definition node G p q n a b v (M:derives G (frame p)) (O:derives G (obs p n (binary (tag q) a b) v)):
 derives G (view p q n a b v).
Proof.
 eapply or_elim;[exact (unfold_obs G p n (binary (tag q) a b) v M O)|eapply fixed_node;[apply under;exact M|apply here]|].
 eapply (run (options q) _ (p 0) (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) (query n (binary (tag q) a b) v)).
 - destruct q;[split;[apply (binder_case _ p false)|exact tt]|split;[apply (binder_case _ p true)|exact tt]|
   repeat first [split|apply rigid_case|apply beta_case|exact tt]].
 - eapply ArithmeticRelativeArgumentPruning.prune;[apply plan|reflexivity|apply here].
Defined.
End ArithmeticParallelPassNodeView.
Print Assumptions ArithmeticParallelPassNodeView.node.
