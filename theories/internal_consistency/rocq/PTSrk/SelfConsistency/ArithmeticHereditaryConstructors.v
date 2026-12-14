(** Every literal hereditary-graph constructor, with all original guards.
    Local-variable bounds follow from the new head and existing recursive facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstruction.
Module ArithmeticHereditaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticHereditaryConstruction.ArithmeticHereditaryConstruction.
Definition head_field G W op xs j (H:derives G (Le (query op xs) W)) :
  derives G (Le (nth j xs Zero) W).
Proof. eapply transitive;[apply call_field|exact H]. Defined.
Definition recursive_field G W T op xs j (H:derives G (fact T (Succ W) op xs)) :
  derives G (Le (nth j xs Zero) W).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot op) xs j H). Defined.

Definition get_zero G W R d T E u (HM:derives G (model W R d T (Succ W)))
  (HW:derives G (Le (query EnvGet [binary GExtend (E) (u);Zero;u]) W)) : derives G (fact T (Succ W) EnvGet [binary GExtend (E) (u);Zero;u]).
Proof.
  eapply (instance G (get_zero) 0 W R d T (fun z=>match z with 0=>E|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|z]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W EnvGet [binary GExtend (E) (u);Zero;u] 0 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W EnvGet [binary GExtend (E) (u);Zero;u] 0 HW)].
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition get_successor G W R d T E u i v (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) EnvGet [E;i;v]))
  (HW:derives G (Le (query EnvGet [binary GExtend (E) (u);Succ (i);v]) W)) : derives G (fact T (Succ W) EnvGet [binary GExtend (E) (u);Succ (i);v]).
Proof.
  eapply (instance G (get_successor) 1 W R d T (fun z=>match z with 0=>E|1=>u|2=>i|_=>v end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W EnvGet [binary GExtend (E) (u);Succ (i);v] 0 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W EnvGet [binary GExtend (E) (u);Succ (i);v] 0 HW)].
    + eapply transitive;[apply successor_right,reflexive|exact (head_field G W EnvGet [binary GExtend (E) (u);Succ (i);v] 1 HW)].
    + exact (head_field G W EnvGet [binary GExtend (E) (u);Succ (i);v] 2 HW).
  - apply eq_reflexivity.
  - change (derives G (And (inst (query EnvGet [E;i;v]) (predicate T (Succ W))) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition shift_empty G W R d T  (HM:derives G (model W R d T (Succ W)))
  (HW:derives G (Le (query EnvShift [atom GEmpty;atom GEmpty]) W)) : derives G (fact T (Succ W) EnvShift [atom GEmpty;atom GEmpty]).
Proof.
  eapply (instance G (shift_empty) 2 W R d T (fun _=>Zero));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros z Hz;cbn in Hz;exfalso;lia.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition shift_extension G W R d T E u F v (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) EnvShift [E;F]))
  (HX0:derives G (ArithmeticCheckerFacts.fact R d Shift [Zero;u;v]))
  (HW:derives G (Le (query EnvShift [binary GExtend (E) (u);binary GExtend (F) (v)]) W)) : derives G (fact T (Succ W) EnvShift [binary GExtend (E) (u);binary GExtend (F) (v)]).
Proof.
  eapply (instance G (shift_extension) 3 W R d T (fun z=>match z with 0=>E|1=>u|2=>F|_=>v end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W EnvShift [binary GExtend (E) (u);binary GExtend (F) (v)] 0 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W EnvShift [binary GExtend (E) (u);binary GExtend (F) (v)] 0 HW)].
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W EnvShift [binary GExtend (E) (u);binary GExtend (F) (v)] 1 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W EnvShift [binary GExtend (E) (u);binary GExtend (F) (v)] 1 HW)].
  - apply eq_reflexivity.
  - change (derives G (And (inst (query EnvShift [E;F]) (predicate T (Succ W))) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply eq_reflexivity.
  - change (derives G (And (inst (invoke Shift [Zero;u;v]) (predicate R d)) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HX0|].
    apply eq_reflexivity.
Defined.

Definition identity_empty G W R d T  (HM:derives G (model W R d T (Succ W)))
  (HW:derives G (Le (query Identity [Zero;atom GEmpty]) W)) : derives G (fact T (Succ W) Identity [Zero;atom GEmpty]).
Proof.
  eapply (instance G (identity_empty) 4 W R d T (fun _=>Zero));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros z Hz;cbn in Hz;exfalso;lia.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition identity_extension G W R d T n E F (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) Identity [n;E]))
  (HP1:derives G (fact T (Succ W) EnvShift [E;F]))
  (HW:derives G (Le (query Identity [Succ (n);binary GExtend (F) (unary TVar (nc 0))]) W)) : derives G (fact T (Succ W) Identity [Succ (n);binary GExtend (F) (unary TVar (nc 0))]).
Proof.
  eapply (instance G (identity_extension) 5 W R d T (fun z=>match z with 0=>n|1=>E|_=>F end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|z]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[apply successor_right,reflexive|exact (head_field G W Identity [Succ (n);binary GExtend (F) (unary TVar (nc 0))] 0 HW)].
    + exact (recursive_field G W T Identity [n;E] 1 HP0).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Identity [Succ (n);binary GExtend (F) (unary TVar (nc 0))] 1 HW)].
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Identity [n;E]) (predicate T (Succ W))) (And (inst (query EnvShift [E;F]) (predicate T (Succ W))) (Eq Zero Zero))));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply and_intro;[exact HP1|].
    apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition push_zero G W R d T n u E (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) Identity [n;E]))
  (HW:derives G (Le (query Push [Zero;n;u;binary GExtend (E) (u)]) W)) : derives G (fact T (Succ W) Push [Zero;n;u;binary GExtend (E) (u)]).
Proof.
  eapply (instance G (push_zero) 6 W R d T (fun z=>match z with 0=>n|1=>u|_=>E end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|z]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W Push [Zero;n;u;binary GExtend (E) (u)] 1 HW).
    + exact (head_field G W Push [Zero;n;u;binary GExtend (E) (u)] 2 HW).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Push [Zero;n;u;binary GExtend (E) (u)] 3 HW)].
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Identity [n;E]) (predicate T (Succ W))) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition push_successor G W R d T m n u E F (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) Push [m;n;u;E]))
  (HP1:derives G (fact T (Succ W) EnvShift [E;F]))
  (HW:derives G (Le (query Push [Succ (m);n;u;binary GExtend (F) (unary TVar (nc 0))]) W)) : derives G (fact T (Succ W) Push [Succ (m);n;u;binary GExtend (F) (unary TVar (nc 0))]).
Proof.
  eapply (instance G (push_successor) 7 W R d T (fun z=>match z with 0=>m|1=>n|2=>u|3=>E|_=>F end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|z]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[apply successor_right,reflexive|exact (head_field G W Push [Succ (m);n;u;binary GExtend (F) (unary TVar (nc 0))] 0 HW)].
    + exact (head_field G W Push [Succ (m);n;u;binary GExtend (F) (unary TVar (nc 0))] 1 HW).
    + exact (head_field G W Push [Succ (m);n;u;binary GExtend (F) (unary TVar (nc 0))] 2 HW).
    + exact (recursive_field G W T Push [m;n;u;E] 3 HP0).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Push [Succ (m);n;u;binary GExtend (F) (unary TVar (nc 0))] 3 HW)].
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Push [m;n;u;E]) (predicate T (Succ W))) (And (inst (query EnvShift [E;F]) (predicate T (Succ W))) (Eq Zero Zero))));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply and_intro;[exact HP1|].
    apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition replace_sort G W R d T r n E a (HM:derives G (model W R d T (Succ W)))
  (HX0:derives G (ArithmeticCheckerFacts.fact R d Scope [n;unary TSort (a)]))
  (HW:derives G (Le (query Replace [r;n;E;unary TSort (a);unary TSort (a)]) W)) : derives G (fact T (Succ W) Replace [r;n;E;unary TSort (a);unary TSort (a)]).
Proof.
  eapply (instance G (replace_sort) 8 W R d T (fun z=>match z with 0=>r|1=>n|2=>E|_=>a end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W Replace [r;n;E;unary TSort (a);unary TSort (a)] 0 HW).
    + exact (head_field G W Replace [r;n;E;unary TSort (a);unary TSort (a)] 1 HW).
    + exact (head_field G W Replace [r;n;E;unary TSort (a);unary TSort (a)] 2 HW).
    + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact (head_field G W Replace [r;n;E;unary TSort (a);unary TSort (a)] 3 HW)].
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - change (derives G (And (inst (invoke Scope [n;unary TSort (a)]) (predicate R d)) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HX0|].
    apply eq_reflexivity.
Defined.

Definition replace_variable G W R d T r n E a i u (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) EnvGet [E;i;u]))
  (HX0:derives G (ArithmeticCheckerFacts.fact R d Natural [a;i]))
  (HW:derives G (Le (query Replace [r;n;E;unary TVar (a);u]) W)) : derives G (fact T (Succ W) Replace [r;n;E;unary TVar (a);u]).
Proof.
  eapply (instance G (replace_variable) 9 W R d T (fun z=>match z with 0=>r|1=>n|2=>E|3=>a|4=>i|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|[|z]]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W Replace [r;n;E;unary TVar (a);u] 0 HW).
    + exact (head_field G W Replace [r;n;E;unary TVar (a);u] 1 HW).
    + exact (head_field G W Replace [r;n;E;unary TVar (a);u] 2 HW).
    + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact (head_field G W Replace [r;n;E;unary TVar (a);u] 3 HW)].
    + exact (recursive_field G W T EnvGet [E;i;u] 1 HP0).
    + exact (head_field G W Replace [r;n;E;unary TVar (a);u] 4 HW).
  - apply eq_reflexivity.
  - change (derives G (And (inst (query EnvGet [E;i;u]) (predicate T (Succ W))) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply eq_reflexivity.
  - change (derives G (And (inst (invoke Natural [a;i]) (predicate R d)) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HX0|].
    apply eq_reflexivity.
Defined.

Definition replace_product G W R d T r n E a b u v F (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) Replace [r;n;E;a;u]))
  (HP1:derives G (fact T (Succ W) EnvShift [E;F]))
  (HP2:derives G (fact T (Succ W) Replace [r;Succ (n);binary GExtend (F) (unary TVar (nc 0));b;v]))
  (HW:derives G (Le (query Replace [r;n;E;binary TPi (a) (b);binary TPi (u) (v)]) W)) : derives G (fact T (Succ W) Replace [r;n;E;binary TPi (a) (b);binary TPi (u) (v)]).
Proof.
  eapply (instance G (replace_binder TPi) 10 W R d T (fun z=>match z with 0=>r|1=>n|2=>E|3=>a|4=>b|5=>u|6=>v|_=>F end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|[|[|[|z]]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W Replace [r;n;E;binary TPi (a) (b);binary TPi (u) (v)] 0 HW).
    + exact (head_field G W Replace [r;n;E;binary TPi (a) (b);binary TPi (u) (v)] 1 HW).
    + exact (head_field G W Replace [r;n;E;binary TPi (a) (b);binary TPi (u) (v)] 2 HW).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Replace [r;n;E;binary TPi (a) (b);binary TPi (u) (v)] 3 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Replace [r;n;E;binary TPi (a) (b);binary TPi (u) (v)] 3 HW)].
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Replace [r;n;E;binary TPi (a) (b);binary TPi (u) (v)] 4 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Replace [r;n;E;binary TPi (a) (b);binary TPi (u) (v)] 4 HW)].
    + exact (recursive_field G W T EnvShift [E;F] 1 HP1).
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Replace [r;n;E;a;u]) (predicate T (Succ W))) (And (inst (query EnvShift [E;F]) (predicate T (Succ W))) (And (inst (query Replace [r;Succ (n);binary GExtend (F) (unary TVar (nc 0));b;v]) (predicate T (Succ W))) (Eq Zero Zero)))));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply and_intro;[exact HP1|].
    apply and_intro;[exact HP2|].
    apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition replace_lambda G W R d T r n E a b u v F (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) Replace [r;n;E;a;u]))
  (HP1:derives G (fact T (Succ W) EnvShift [E;F]))
  (HP2:derives G (fact T (Succ W) Replace [r;Succ (n);binary GExtend (F) (unary TVar (nc 0));b;v]))
  (HW:derives G (Le (query Replace [r;n;E;binary TLam (a) (b);binary TLam (u) (v)]) W)) : derives G (fact T (Succ W) Replace [r;n;E;binary TLam (a) (b);binary TLam (u) (v)]).
Proof.
  eapply (instance G (replace_binder TLam) 11 W R d T (fun z=>match z with 0=>r|1=>n|2=>E|3=>a|4=>b|5=>u|6=>v|_=>F end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|[|[|[|z]]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W Replace [r;n;E;binary TLam (a) (b);binary TLam (u) (v)] 0 HW).
    + exact (head_field G W Replace [r;n;E;binary TLam (a) (b);binary TLam (u) (v)] 1 HW).
    + exact (head_field G W Replace [r;n;E;binary TLam (a) (b);binary TLam (u) (v)] 2 HW).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Replace [r;n;E;binary TLam (a) (b);binary TLam (u) (v)] 3 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Replace [r;n;E;binary TLam (a) (b);binary TLam (u) (v)] 3 HW)].
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Replace [r;n;E;binary TLam (a) (b);binary TLam (u) (v)] 4 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Replace [r;n;E;binary TLam (a) (b);binary TLam (u) (v)] 4 HW)].
    + exact (recursive_field G W T EnvShift [E;F] 1 HP1).
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Replace [r;n;E;a;u]) (predicate T (Succ W))) (And (inst (query EnvShift [E;F]) (predicate T (Succ W))) (And (inst (query Replace [r;Succ (n);binary GExtend (F) (unary TVar (nc 0));b;v]) (predicate T (Succ W))) (Eq Zero Zero)))));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply and_intro;[exact HP1|].
    apply and_intro;[exact HP2|].
    apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition replace_application G W R d T r n E f u F x v (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) Replace [r;n;E;f;F]))
  (HP1:derives G (fact T (Succ W) Replace [r;n;E;u;x]))
  (HP2:derives G (fact T (Succ W) Apply [r;n;F;x;v]))
  (HW:derives G (Le (query Replace [r;n;E;binary TApp (f) (u);v]) W)) : derives G (fact T (Succ W) Replace [r;n;E;binary TApp (f) (u);v]).
Proof.
  eapply (instance G (replace_application) 12 W R d T (fun z=>match z with 0=>r|1=>n|2=>E|3=>f|4=>u|5=>F|6=>x|_=>v end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|[|[|[|z]]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W Replace [r;n;E;binary TApp (f) (u);v] 0 HW).
    + exact (head_field G W Replace [r;n;E;binary TApp (f) (u);v] 1 HW).
    + exact (head_field G W Replace [r;n;E;binary TApp (f) (u);v] 2 HW).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Replace [r;n;E;binary TApp (f) (u);v] 3 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Replace [r;n;E;binary TApp (f) (u);v] 3 HW)].
    + exact (recursive_field G W T Replace [r;n;E;f;F] 4 HP0).
    + exact (recursive_field G W T Replace [r;n;E;u;x] 4 HP1).
    + exact (head_field G W Replace [r;n;E;binary TApp (f) (u);v] 4 HW).
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Replace [r;n;E;f;F]) (predicate T (Succ W))) (And (inst (query Replace [r;n;E;u;x]) (predicate T (Succ W))) (And (inst (query Apply [r;n;F;x;v]) (predicate T (Succ W))) (Eq Zero Zero)))));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply and_intro;[exact HP1|].
    apply and_intro;[exact HP2|].
    apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition apply_sort G W R d T r n a u (HM:derives G (model W R d T (Succ W)))
  (HW:derives G (Le (query Apply [r;n;unary TSort (a);u;binary TApp (unary TSort (a)) (u)]) W)) : derives G (fact T (Succ W) Apply [r;n;unary TSort (a);u;binary TApp (unary TSort (a)) (u)]).
Proof.
  eapply (instance G (apply_leaf TSort) 13 W R d T (fun z=>match z with 0=>r|1=>n|2=>a|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W Apply [r;n;unary TSort (a);u;binary TApp (unary TSort (a)) (u)] 0 HW).
    + exact (head_field G W Apply [r;n;unary TSort (a);u;binary TApp (unary TSort (a)) (u)] 1 HW).
    + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact (head_field G W Apply [r;n;unary TSort (a);u;binary TApp (unary TSort (a)) (u)] 2 HW)].
    + exact (head_field G W Apply [r;n;unary TSort (a);u;binary TApp (unary TSort (a)) (u)] 3 HW).
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition apply_variable G W R d T r n a u (HM:derives G (model W R d T (Succ W)))
  (HW:derives G (Le (query Apply [r;n;unary TVar (a);u;binary TApp (unary TVar (a)) (u)]) W)) : derives G (fact T (Succ W) Apply [r;n;unary TVar (a);u;binary TApp (unary TVar (a)) (u)]).
Proof.
  eapply (instance G (apply_leaf TVar) 14 W R d T (fun z=>match z with 0=>r|1=>n|2=>a|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W Apply [r;n;unary TVar (a);u;binary TApp (unary TVar (a)) (u)] 0 HW).
    + exact (head_field G W Apply [r;n;unary TVar (a);u;binary TApp (unary TVar (a)) (u)] 1 HW).
    + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact (head_field G W Apply [r;n;unary TVar (a);u;binary TApp (unary TVar (a)) (u)] 2 HW)].
    + exact (head_field G W Apply [r;n;unary TVar (a);u;binary TApp (unary TVar (a)) (u)] 3 HW).
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition apply_product G W R d T r n a b u (HM:derives G (model W R d T (Succ W)))
  (HW:derives G (Le (query Apply [r;n;binary TPi (a) (b);u;binary TApp (binary TPi (a) (b)) (u)]) W)) : derives G (fact T (Succ W) Apply [r;n;binary TPi (a) (b);u;binary TApp (binary TPi (a) (b)) (u)]).
Proof.
  eapply (instance G (apply_node TPi) 15 W R d T (fun z=>match z with 0=>r|1=>n|2=>a|3=>b|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|z]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W Apply [r;n;binary TPi (a) (b);u;binary TApp (binary TPi (a) (b)) (u)] 0 HW).
    + exact (head_field G W Apply [r;n;binary TPi (a) (b);u;binary TApp (binary TPi (a) (b)) (u)] 1 HW).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Apply [r;n;binary TPi (a) (b);u;binary TApp (binary TPi (a) (b)) (u)] 2 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Apply [r;n;binary TPi (a) (b);u;binary TApp (binary TPi (a) (b)) (u)] 2 HW)].
    + exact (head_field G W Apply [r;n;binary TPi (a) (b);u;binary TApp (binary TPi (a) (b)) (u)] 3 HW).
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition apply_application G W R d T r n a b u (HM:derives G (model W R d T (Succ W)))
  (HW:derives G (Le (query Apply [r;n;binary TApp (a) (b);u;binary TApp (binary TApp (a) (b)) (u)]) W)) : derives G (fact T (Succ W) Apply [r;n;binary TApp (a) (b);u;binary TApp (binary TApp (a) (b)) (u)]).
Proof.
  eapply (instance G (apply_node TApp) 16 W R d T (fun z=>match z with 0=>r|1=>n|2=>a|3=>b|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|z]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W Apply [r;n;binary TApp (a) (b);u;binary TApp (binary TApp (a) (b)) (u)] 0 HW).
    + exact (head_field G W Apply [r;n;binary TApp (a) (b);u;binary TApp (binary TApp (a) (b)) (u)] 1 HW).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Apply [r;n;binary TApp (a) (b);u;binary TApp (binary TApp (a) (b)) (u)] 2 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Apply [r;n;binary TApp (a) (b);u;binary TApp (binary TApp (a) (b)) (u)] 2 HW)].
    + exact (head_field G W Apply [r;n;binary TApp (a) (b);u;binary TApp (binary TApp (a) (b)) (u)] 3 HW).
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition apply_beta G W R d T r n a t u v (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) SubstituteForm [r;Zero;n;t;u;v]))
  (HW:derives G (Le (query Apply [Succ (r);n;binary TLam (a) (t);u;v]) W)) : derives G (fact T (Succ W) Apply [Succ (r);n;binary TLam (a) (t);u;v]).
Proof.
  eapply (instance G (apply_beta) 17 W R d T (fun z=>match z with 0=>r|1=>n|2=>a|3=>t|4=>u|_=>v end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|[|z]]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[apply successor_right,reflexive|exact (head_field G W Apply [Succ (r);n;binary TLam (a) (t);u;v] 0 HW)].
    + exact (head_field G W Apply [Succ (r);n;binary TLam (a) (t);u;v] 1 HW).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Apply [Succ (r);n;binary TLam (a) (t);u;v] 2 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Apply [Succ (r);n;binary TLam (a) (t);u;v] 2 HW)].
    + exact (head_field G W Apply [Succ (r);n;binary TLam (a) (t);u;v] 3 HW).
    + exact (head_field G W Apply [Succ (r);n;binary TLam (a) (t);u;v] 4 HW).
  - apply eq_reflexivity.
  - change (derives G (And (inst (query SubstituteForm [r;Zero;n;t;u;v]) (predicate T (Succ W))) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition substitute G W R d T r m n t u v E (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) Push [m;n;u;E]))
  (HP1:derives G (fact T (Succ W) Replace [r;Add (m) (n);E;t;v]))
  (HW:derives G (Le (query SubstituteForm [r;m;n;t;u;v]) W)) : derives G (fact T (Succ W) SubstituteForm [r;m;n;t;u;v]).
Proof.
  eapply (instance G (substitute_form) 18 W R d T (fun z=>match z with 0=>r|1=>m|2=>n|3=>t|4=>u|5=>v|_=>E end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|[|[|z]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W SubstituteForm [r;m;n;t;u;v] 0 HW).
    + exact (head_field G W SubstituteForm [r;m;n;t;u;v] 1 HW).
    + exact (head_field G W SubstituteForm [r;m;n;t;u;v] 2 HW).
    + exact (head_field G W SubstituteForm [r;m;n;t;u;v] 3 HW).
    + exact (head_field G W SubstituteForm [r;m;n;t;u;v] 4 HW).
    + exact (head_field G W SubstituteForm [r;m;n;t;u;v] 5 HW).
    + exact (recursive_field G W T Push [m;n;u;E] 3 HP0).
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Push [m;n;u;E]) (predicate T (Succ W))) (And (inst (query Replace [r;Add (m) (n);E;t;v]) (predicate T (Succ W))) (Eq Zero Zero))));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply and_intro;[exact HP1|].
    apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition scope_empty G W R d T n (HM:derives G (model W R d T (Succ W)))
  (HW:derives G (Le (query EnvScope [n;Zero;atom GEmpty]) W)) : derives G (fact T (Succ W) EnvScope [n;Zero;atom GEmpty]).
Proof.
  eapply (instance G (scope_empty) 19 W R d T (fun z=>match z with _=>n end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|z] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W EnvScope [n;Zero;atom GEmpty] 0 HW).
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition scope_extension G W R d T n k E u (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) EnvScope [n;k;E]))
  (HX0:derives G (ArithmeticCheckerFacts.fact R d Scope [n;u]))
  (HW:derives G (Le (query EnvScope [n;Succ (k);binary GExtend (E) (u)]) W)) : derives G (fact T (Succ W) EnvScope [n;Succ (k);binary GExtend (E) (u)]).
Proof.
  eapply (instance G (scope_extension) 20 W R d T (fun z=>match z with 0=>n|1=>k|2=>E|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (head_field G W EnvScope [n;Succ (k);binary GExtend (E) (u)] 0 HW).
    + eapply transitive;[apply successor_right,reflexive|exact (head_field G W EnvScope [n;Succ (k);binary GExtend (E) (u)] 1 HW)].
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W EnvScope [n;Succ (k);binary GExtend (E) (u)] 2 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W EnvScope [n;Succ (k);binary GExtend (E) (u)] 2 HW)].
  - apply eq_reflexivity.
  - change (derives G (And (inst (query EnvScope [n;k;E]) (predicate T (Succ W))) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply eq_reflexivity.
  - change (derives G (And (inst (invoke Scope [n;u]) (predicate R d)) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HX0|].
    apply eq_reflexivity.
Defined.
End ArithmeticHereditaryConstructors.
Print Assumptions ArithmeticHereditaryConstructors.get_zero.
Print Assumptions ArithmeticHereditaryConstructors.get_successor.
Print Assumptions ArithmeticHereditaryConstructors.shift_empty.
Print Assumptions ArithmeticHereditaryConstructors.shift_extension.
Print Assumptions ArithmeticHereditaryConstructors.identity_empty.
Print Assumptions ArithmeticHereditaryConstructors.identity_extension.
Print Assumptions ArithmeticHereditaryConstructors.push_zero.
Print Assumptions ArithmeticHereditaryConstructors.push_successor.
Print Assumptions ArithmeticHereditaryConstructors.replace_sort.
Print Assumptions ArithmeticHereditaryConstructors.replace_variable.
Print Assumptions ArithmeticHereditaryConstructors.replace_product.
Print Assumptions ArithmeticHereditaryConstructors.replace_lambda.
Print Assumptions ArithmeticHereditaryConstructors.replace_application.
Print Assumptions ArithmeticHereditaryConstructors.apply_sort.
Print Assumptions ArithmeticHereditaryConstructors.apply_variable.
Print Assumptions ArithmeticHereditaryConstructors.apply_product.
Print Assumptions ArithmeticHereditaryConstructors.apply_application.
Print Assumptions ArithmeticHereditaryConstructors.apply_beta.
Print Assumptions ArithmeticHereditaryConstructors.substitute.
Print Assumptions ArithmeticHereditaryConstructors.scope_empty.
Print Assumptions ArithmeticHereditaryConstructors.scope_extension.
