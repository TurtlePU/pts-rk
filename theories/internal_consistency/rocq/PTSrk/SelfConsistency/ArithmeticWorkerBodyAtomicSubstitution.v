(** Atomic images cannot introduce a beta redex. This bounded induction
    reads the seven clauses of original substitution and keeps both the
    normal and atomic normal conclusions for every binder cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticStrongInduction
 ArithmeticPrefixRules ArithmeticInductionSyntax ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticCallSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseArguments
 ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornCases ArithmeticNormalConstructors
 ArithmeticFactTransport ArithmeticNormalViews ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticReadbackNodeCases
 ArithmeticReadbackImageSyntax ArithmeticNormalCallBounds ArithmeticNormalAtomicView ArithmeticAtomicNormalPromotion ArithmeticShiftScopeNodes
 ArithmeticHereditaryNormalSetup ArithmeticWorkerBodyAtomicSyntax ArithmeticWorkerBodyAtomicFields ArithmeticModelCarrier ArithmeticSubstitutionScope ArithmeticScopeCarrier ArithmeticNormalEnvironmentBounds ArithmeticAuxiliaryScope
 ArithmeticAdditionCancellation.
Module ArithmeticWorkerBodyAtomicSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseArguments.ArithmeticClauseArguments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
 ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticWorkerBodyAtomicSyntax.ArithmeticWorkerBodyAtomicSyntax ArithmeticWorkerBodyAtomicFields.ArithmeticWorkerBodyAtomicFields.

Definition align_before G F t u (H:derives G (Eq t u)) (I:derives G (ArithmeticInductionSyntax.before F t)) :
 derives G (ArithmeticInductionSyntax.before F u).
Proof. pose proof (eq_subst G t u (ArithmeticInductionSyntax.past F)) as D;rewrite !ArithmeticInductionSyntax.past_inst in D;exact (D H I). Defined.

Definition node G mode q P W R n k x k' x' a b v w
 (M:derives G (models P W R)) (I:derives G (ArithmeticInductionSyntax.before (property P W R) (binary (tag q) a b)))
 (N:derives G (seen mode P (Succ n) (binary (tag q) a b))) (A:derives G (seen false P n x))
 (X:derives G (seen false P (next q n) x')) (S:derives G (scope P n (binary (tag q) v w)))
 (K:derives G (Le (Add n (binary (tag q) a b)) (fuel P))) (V:derives G (Le (binary (tag q) v w) (worker_bound P)))
 (FL:derives G (sub W R k x a v)) (FR:derives G (sub W R k' x' b w)) : derives G (seen mode P n (binary (tag q) v w)).
Proof.
 pose proof (and_left _ _ _ M) as MP.
 pose proof (ArithmeticNormalViews.node_children _ q _ _ _ _ _ _ _ _ (normal_model _ _ MP) (as_root _ mode q P _ _ _ MP N)) as CN.
 pose proof (ArithmeticScopeViews.node_children _ q _ _ _ _ _ (original_model _ _ MP) S) as CS.
 eapply (finish_root _ mode q P);[exact MP|exact N|].
 eapply (ArithmeticNormalConstructors.node _ q);[exact (normal_model _ _ MP)| | |].
 - eapply use;[eapply available;[exact I|apply first_bound]|exact FL|eapply and_left;exact CN|exact A|eapply and_left;exact CS|].
   eapply first;[apply first_bound|exact K].
 - eapply (use _ true P W R b (next q n));[eapply available;[exact I|apply second_bound]|exact FR| |exact X|eapply and_right;exact CS|].
   + pose proof (and_right _ _ _ CN) as body;unfold ArithmeticNormalViews.children in CN;rewrite ArithmeticShiftScopeNodes.next_succ in body;exact body.
   + eapply second;[apply second_bound|exact K].
 - eapply transitive;[apply ArithmeticNormalCallBounds.kind_bound|eapply head;[exact MP|apply successor_right;exact (base _ _ _ _ K)|exact V]].
Defined.

Local Ltac enter G P W R n k x t u mode MS I N A S K B len cl args lhs rhs :=
 let pm:=fresh "models" in pose proof (push len W G _ MS) as pm;unfold raise in pm;rewrite models_rename in pm;
 let pi:=fresh "source_prior" in pose proof (push len W G _ I) as pi;unfold raise in pi;rewrite ArithmeticInductionSyntax.before_rename,property_rename in pi;
 let pn:=fresh "normal_source" in pose proof (push len W G _ N) as pn;unfold raise,seen in pn;rewrite fact_rename in pn;cbn [map rename_term] in pn;
 let pa:=fresh "atomic_image" in pose proof (push len W G _ A) as pa;unfold raise,seen in pa;rewrite fact_rename in pa;cbn [map rename_term] in pa;
 let ps:=fresh "scope_result" in pose proof (push len W G _ S) as ps;unfold raise,scope in ps;rewrite fact_rename in ps;cbn [map rename_term] in ps;
 let pk:=fresh "source_size" in pose proof (push len W G _ K) as pk;unfold raise in pk;cbn [rename_formula rename_term] in pk;
 let pb:=fresh "result_size" in pose proof (push len W G _ B) as pb;unfold raise in pb;cbn [rename_formula rename_term] in pb;
 unfold branch,raise,seen;rewrite fact_rename;cbn [map rename_term];
 match goal with |-derives (?C::?J) _=>
 pose proof (argument _ cl R (Succ W) Substitute args [k;x;t;u] 1 eq_refl (here J C)) as EX;
 pose proof (argument _ cl R (Succ W) Substitute args [k;x;t;u] 2 eq_refl (here J C)) as ET;
 pose proof (argument _ cl R (Succ W) Substitute args [k;x;t;u] 3 eq_refl (here J C)) as EU;
 cbn [nth] in EX,ET,EU;
 pose proof (under _ C _ pm) as M;pose proof (and_left _ _ _ M) as MP;
 assert (lim:derives (C::J) (Le (Add (up len n) lhs) (fuel (up_parameters len P)))) by
   (eapply left_equality;[apply addition_right,symmetry;exact ET|relax pk]);
 assert (size:derives (C::J) (Le rhs (worker_bound (up_parameters len P)))) by (eapply left_equality;[apply symmetry;exact EU|relax pb]);
 assert (scoped:derives (C::J) (scope (up_parameters len P) (up len n) rhs)) by
   (eapply ArithmeticFactTransport.transport;[|relax ps];split;[apply eq_reflexivity|split;[apply symmetry;exact EU|exact tt]]);
 assert (src:derives (C::J) (seen mode (up_parameters len P) (Succ (up len n)) lhs)) by
   (eapply ArithmeticFactTransport.transport;[|relax pn];split;[apply eq_reflexivity|split;[apply symmetry;exact ET|exact tt]]);
 assert (img:derives (C::J) (seen false (up_parameters len P) (up len n) (Var 1))) by
   (eapply ArithmeticFactTransport.transport;[|relax pa];split;[apply eq_reflexivity|split;[apply symmetry;exact EX|exact tt]]);
 eapply (ArithmeticFactTransport.transport _ _ _ _ [up len n;rhs]);[split;[apply eq_reflexivity|split;[exact EU|exact tt]]|];
 pose proof (under _ C _ pi) as prior
 end.
Local Ltac leaf G P W R n k x t u mode M I N A S K B len cl var a z :=
 let MP:=ident:(MP) in let scoped:=ident:(scoped) in let lim:=ident:(lim) in let size:=ident:(size) in
 let src:=constr:(unary (ArithmeticNormalConstructors.leaf_tag var) a) in let outp:=constr:(unary (ArithmeticNormalConstructors.leaf_tag var) z) in
 let args:=constr:([Var 0;Var 1;src;outp]) in
 enter G P W R n k x t u mode M I N A S K B len cl args src outp;
 eapply (sort_or_variable _ mode var (up_parameters len P));[exact MP|exact scoped|eapply head;[exact MP|apply successor_right;eapply base;exact lim|exact size]].
Local Ltac premise_at c j args name :=
 match goal with |-derives (?F::?C) _=>pose proof (premise _ c _ _ _ j _ args ltac:(cbn;lia) eq_refl (here C F)) as name end.
Definition step G mode P W R t n k x u (MS:derives G (models P W R))
 (I:derives G (ArithmeticInductionSyntax.before (property P W R) t)) (F:derives G (sub W R k x t u))
 (N:derives G (seen mode P (Succ n) t)) (A:derives G (seen false P n x)) (S:derives G (scope P n u))
 (K:derives G (Le (Add n t) (fuel P))) : derives G (seen mode P n u).
Proof.
 pose proof (field G P W R 3 Substitute [k;x;t;u] MS F) as B;cbn [nth] in B.
 eapply checker;[|eapply and_left;eapply and_right;exact MS|eapply and_left;exact F|eapply and_right;exact F].
 change (branches [subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application]
  G W R (Succ W) (invoke Substitute [k;x;t;u]) (seen mode P n u)).
 split;[leaf G P W R n k x t u mode MS I N A S K B 4 subst_sort false (Var 2) (Var 2)|].
 split;[leaf G P W R n k x t u mode MS I N A S K B 4 subst_below true (Var 2) (Var 2)|].
 split;[|].
 { enter G P W R n k x t u mode MS I N A S K B 3 subst_selected [Var 0;Var 1;unary TVar (Var 2);Var 1] (unary TVar (Var 2)) (Var 1).
   eapply (promote _ mode (up_parameters 3 P));[exact MP|exact img]. }
 split;[leaf G P W R n k x t u mode MS I N A S K B 5 subst_above true (Var 2) (Var 3)|].
 Local Ltac assemble mode P len q older :=
 let M:=ident:(M) in let src:=ident:(src) in let img:=ident:(img) in let scoped:=ident:(scoped) in let lim:=ident:(lim) in let size:=ident:(size) in let left_sub:=ident:(left_sub) in let right_sub:=ident:(right_sub) in let ET:=ident:(ET) in let prior:=ident:(prior) in
 eapply (node _ mode q (up_parameters len P));[exact M| |exact src|exact img| |exact scoped|exact lim|exact size|exact left_sub|exact right_sub];
 [eapply align_before;[apply symmetry;exact ET|exact prior]|older].
 Local Ltac binder G P W R n k x t u mode MS I N A S K B q tg :=
 let shrink:=ident:(shrink) in let left_sub:=ident:(left_sub) in let right_sub:=ident:(right_sub) in
 let lhs:=constr:(binary tg (Var 2) (Var 3)) in let rhs:=constr:(binary tg (Var 4) (Var 5)) in let clause:=constr:(subst_binder tg) in
 enter G P W R n k x t u mode MS I N A S K B 7 clause [Var 0;Var 1;lhs;rhs] lhs rhs;
 premise_at clause 0 [Zero;Var 1;Var 6] shrink;
 premise_at clause 1 [Var 0;Var 1;Var 2;Var 4] left_sub;
 premise_at clause 2 [Succ (Var 0);Var 6;Var 3;Var 5] right_sub;
 assemble mode P 7 q ltac:(eapply (lifted _ (up_parameters 7 P) (up 7 W) (up 7 R) (up 7 n) (Var 1) (Var 6));[eassumption|eapply base;eassumption|eassumption|eassumption]).
 split;[binder G P W R n k x t u mode MS I N A S K B PiNode TPi|]. split;[binder G P W R n k x t u mode MS I N A S K B LamNode TLam|]. split;[|exact tt].
 enter G P W R n k x t u mode MS I N A S K B 6 subst_application
   [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] (binary TApp (Var 2) (Var 3)) (binary TApp (Var 4) (Var 5)).
 premise_at subst_application 0 [Var 0;Var 1;Var 2;Var 4] left_sub.
 premise_at subst_application 1 [Var 0;Var 1;Var 3;Var 5] right_sub.
 assemble mode P 6 AppNode ltac:(exact img).
Defined.

Definition at_step G mode P W R t (MS:derives G (models P W R))
 (I:derives G (ArithmeticInductionSyntax.before (property P W R) t)) : derives G (at_code mode P W R t).
Proof.
 pose proof (push 4 (Add W (normal_bound P)) G _ MS) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 4 (Add W (normal_bound P)) G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro;eapply step;
 [relax PM|relax PI|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition preserved G mode P W R t n k x u (MS:derives G (models P W R))
 (F:derives G (sub W R k x t u)) (N:derives G (seen mode P (Succ n) t))
 (A:derives G (seen false P n x)) (S:derives G (scope P n u))
 (K:derives G (Le (Add n t) (fuel P))) : derives G (seen mode P n u).
Proof.
 assert (ind:derives G (All (property P W R))).
 { apply ArithmeticStrongInduction.course_of_values;[apply joint_bounded|].
   pose proof (renaming _ _ Datatypes.S MS) as PM;rewrite models_rename in PM.
   apply all_intro,imp_intro;apply and_intro;eapply at_step;[relax PM|rewrite <-past_property;apply here|relax PM|rewrite <-past_property;apply here]. }
 pose proof (all_elim G _ t ind) as J;rewrite property_inst in J.
 eapply use;[destruct mode;[eapply and_right|eapply and_left];exact J|exact F|exact N|exact A|exact S|exact K].
Defined.
Definition original G mode P W R t n k x u (MS:derives G (models P W R))
 (F:derives G (sub W R k x t u)) (N:derives G (seen mode P (Succ n) t)) (A:derives G (seen false P n x))
 (S:derives G (fact R (Succ W) Scope [Succ n;t])) (K:derives G (Le k n)) : derives G (seen mode P n u).
Proof.
 pose proof (and_left _ _ _ MS) as MP.
 pose proof (field G P W R 0 Scope [Succ n;t] MS S) as BW.
 pose proof (field G P W R 2 Substitute [k;x;t;u] MS F) as TW.
 pose proof (field G P W R 1 Substitute [k;x;t;u] MS F) as XW.
 assert (nW:derives G (Le n (worker_bound P))) by (apply ArithmeticCallBounds.forget_successor;exact BW).
 assert (rawW:derives G (Le W (worker_bound P))) by (do 2 eapply and_right;exact MS).
 assert (unit:derives G (Le (worker_bound P) (fuel P))) by apply ArithmeticAdditionCancellation.extend_right.
 pose proof (ArithmeticNormalEnvironmentBounds.lower _ _ _ _ _ _ _ (capacities _ _ MP) unit) as bound.
 assert (rawroom:derives G (Le (ArithmeticScopeCarrier.scope_limit W) (syntax_bound P))).
 { eapply transitive;[apply ArithmeticNormalEnvironmentBounds.call_two_mono;[apply successor_right;exact rawW|exact rawW]|eapply and_left;exact bound]. }
 eapply preserved;[exact MS|exact F|exact N|exact A| |apply ArithmeticAdditionOrder.monotone;[exact nW|exact TW]].
 eapply ArithmeticSubstitutionScope.scope_substitute;[exact rawroom|eapply and_left;eapply and_right;exact MS|exact (original_model _ _ MP)|exact K|exact S| |exact F].
 eapply (ArithmeticAuxiliaryScope.normal_scope _ false (normal_bound P) (syntax_bound P) (syntax_bound P) (syntax_table P) (normal_table P) (syntax_table P));
 [apply reflexive|exact (original_model _ _ MP)|exact (original_model _ _ MP)|exact (normal_model _ _ MP)|exact A|].
 eapply transitive;[apply ArithmeticNormalEnvironmentBounds.call_two_mono;[apply successor_right;exact nW|exact XW]|eapply and_left;exact bound].
Defined.
End ArithmeticWorkerBodyAtomicSubstitution.
Print Assumptions ArithmeticWorkerBodyAtomicSubstitution.original.
