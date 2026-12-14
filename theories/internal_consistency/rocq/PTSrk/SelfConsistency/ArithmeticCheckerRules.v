(** Literal clauses for all sixteen independent explicit-equality rules. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax
 ArithmeticTreeCodes ArithmeticHornProofs ArithmeticCheckerProgram.
Import ListNotations.
Module ArithmeticCheckerRules.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticCheckerProgram.ArithmeticCheckerProgram.
(** 0: ncode, 1: G, 2: n, 3: scode. *)
Definition rule_empty:=make Rule[(pair_term (nc 0) (codes []));(cj(nc 0)(atom GEmpty));(codes [])]
 []
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: a, 6: avalue. *)
Definition rule_extend:=make Rule[(pair_term (nc 1) (codes [(Var 0);(Var 1);(Var 4);(Var 5)]));(cj (Var 3) (binary GExtend (Var 1) (Var 4)));(codes [(tj (Var 0) (Var 1) (Var 4) (unary TSort (Var 5)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Natural[(Var 5);(Var 6)];invoke Natural[(Var 3);(Succ (Var 2))]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: i, 5: ivalue. *)
Definition rule_sort:=make Rule[(pair_term (nc 2) (codes [(Var 0);(Var 1);(Var 4)]));(tj (Var 0) (Var 1) (unary TSort (Var 4)) (unary TSort(nc 0)));(codes [(cj (Var 0) (Var 1))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Natural[(Var 4);(Var 5)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: i, 5: ivalue, 6: lookup. *)
Definition rule_variable:=make Rule[(pair_term (nc 3) (codes [(Var 0);(Var 1);(Var 4)]));(tj (Var 0) (Var 1) (unary TVar (Var 4)) (Var 6));(codes [(cj (Var 0) (Var 1))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Natural[(Var 4);(Var 5)];invoke Lookup[(Var 1);(Var 5);(Var 6)]]
 [LessEq(Succ (Var 5))(Var 2)].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: B, 6: a, 7: b, 8: avalue, 9: bvalue, 10: maxvalue, 11: maxcode. *)
Definition rule_product:=make Rule[(pair_term (nc 4) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7)]));(tj (Var 0) (Var 1) (binary TPi (Var 4) (Var 5)) (unary TSort (Var 11)));(codes [(tj (Var 0) (Var 1) (Var 4) (unary TSort (Var 6)));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 5) (unary TSort (Var 7)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Succ (Var 2));(Var 5)];invoke Natural[(Var 6);(Var 8)];invoke Natural[(Var 7);(Var 9)];invoke Natural[(Var 3);(Succ (Var 2))];invoke Maximum[(Succ (Var 8));(Var 9);(Var 10)];invoke Natural[(Var 11);(Var 10)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: B, 6: t, 7: a, 8: b, 9: avalue, 10: bvalue. *)
Definition rule_lambda:=make Rule[(pair_term (nc 5) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8)]));(tj (Var 0) (Var 1) (binary TLam (Var 4) (Var 6)) (binary TPi (Var 4) (Var 5)));(codes [(tj (Var 0) (Var 1) (Var 4) (unary TSort (Var 7)));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 5) (unary TSort (Var 8)));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 6) (Var 5))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Succ (Var 2));(Var 5)];invoke Scope[(Succ (Var 2));(Var 6)];invoke Natural[(Var 7);(Var 9)];invoke Natural[(Var 8);(Var 10)];invoke Natural[(Var 3);(Succ (Var 2))]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: B, 6: f, 7: u, 8: Bsub. *)
Definition rule_application:=make Rule[(pair_term (nc 6) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7)]));(tj (Var 0) (Var 1) (binary TApp (Var 6) (Var 7)) (Var 8));(codes [(tj (Var 0) (Var 1) (Var 6) (binary TPi (Var 4) (Var 5)));(tj (Var 0) (Var 1) (Var 7) (Var 4))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Succ (Var 2));(Var 5)];invoke Scope[(Var 2);(Var 6)];invoke Scope[(Var 2);(Var 7)];invoke Substitute[Zero;(Var 7);(Var 5);(Var 8)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: t, 5: A, 6: B, 7: a, 8: avalue. *)
Definition rule_conversion:=make Rule[(pair_term (nc 7) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7)]));(tj (Var 0) (Var 1) (Var 4) (Var 6));(codes [(tj (Var 0) (Var 1) (Var 4) (Var 5));(ej (Var 0) (Var 1) (Var 5) (Var 6) (unary TSort (Var 7)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Var 2);(Var 6)];invoke Natural[(Var 7);(Var 8)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: t, 5: A. *)
Definition rule_reflexivity:=make Rule[(pair_term (nc 8) (codes [(Var 0);(Var 1);(Var 4);(Var 5)]));(ej (Var 0) (Var 1) (Var 4) (Var 4) (Var 5));(codes [(tj (Var 0) (Var 1) (Var 4) (Var 5))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: t, 5: u, 6: A. *)
Definition rule_symmetry:=make Rule[(pair_term (nc 9) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6)]));(ej (Var 0) (Var 1) (Var 5) (Var 4) (Var 6));(codes [(ej (Var 0) (Var 1) (Var 4) (Var 5) (Var 6))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Var 2);(Var 6)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: t, 5: u, 6: v, 7: A. *)
Definition rule_transitivity:=make Rule[(pair_term (nc 10) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7)]));(ej (Var 0) (Var 1) (Var 4) (Var 6) (Var 7));(codes [(ej (Var 0) (Var 1) (Var 4) (Var 5) (Var 7));(ej (Var 0) (Var 1) (Var 5) (Var 6) (Var 7))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Var 2);(Var 6)];invoke Scope[(Var 2);(Var 7)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: B, 6: t, 7: u, 8: a, 9: b, 10: avalue, 11: bvalue, 12: Bsub, 13: tsub. *)
Definition rule_beta:=make Rule[(pair_term (nc 11) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8);(Var 9)]));(ej (Var 0) (Var 1) (binary TApp (binary TLam (Var 4) (Var 6)) (Var 7)) (Var 13) (Var 12));(codes [(tj (Var 0) (Var 1) (Var 4) (unary TSort (Var 8)));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 5) (unary TSort (Var 9)));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 6) (Var 5));(tj (Var 0) (Var 1) (Var 7) (Var 4))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Succ (Var 2));(Var 5)];invoke Scope[(Succ (Var 2));(Var 6)];invoke Scope[(Var 2);(Var 7)];invoke Natural[(Var 8);(Var 10)];invoke Natural[(Var 9);(Var 11)];invoke Natural[(Var 3);(Succ (Var 2))];invoke Substitute[Zero;(Var 7);(Var 5);(Var 12)];invoke Substitute[Zero;(Var 7);(Var 6);(Var 13)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: Ap, 6: B, 7: Bp, 8: a, 9: b, 10: avalue, 11: bvalue, 12: maxvalue, 13: maxcode. *)
Definition rule_product_equality:=make Rule[(pair_term (nc 12) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8);(Var 9)]));(ej (Var 0) (Var 1) (binary TPi (Var 4) (Var 6)) (binary TPi (Var 5) (Var 7)) (unary TSort (Var 13)));(codes [(ej (Var 0) (Var 1) (Var 4) (Var 5) (unary TSort (Var 8)));(ej (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 6) (Var 7) (unary TSort (Var 9)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Succ (Var 2));(Var 6)];invoke Scope[(Succ (Var 2));(Var 7)];invoke Natural[(Var 8);(Var 10)];invoke Natural[(Var 9);(Var 11)];invoke Natural[(Var 3);(Succ (Var 2))];invoke Maximum[(Succ (Var 10));(Var 11);(Var 12)];invoke Natural[(Var 13);(Var 12)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: Ap, 6: B, 7: t, 8: tp, 9: a, 10: b, 11: avalue, 12: bvalue. *)
Definition rule_lambda_equality:=make Rule[(pair_term (nc 13) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8);(Var 9);(Var 10)]));(ej (Var 0) (Var 1) (binary TLam (Var 4) (Var 7)) (binary TLam (Var 5) (Var 8)) (binary TPi (Var 4) (Var 6)));(codes [(ej (Var 0) (Var 1) (Var 4) (Var 5) (unary TSort (Var 9)));(ej (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 7) (Var 8) (Var 6));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 6) (unary TSort (Var 10)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Succ (Var 2));(Var 6)];invoke Scope[(Succ (Var 2));(Var 7)];invoke Scope[(Succ (Var 2));(Var 8)];invoke Natural[(Var 9);(Var 11)];invoke Natural[(Var 10);(Var 12)];invoke Natural[(Var 3);(Succ (Var 2))]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: B, 6: f, 7: fp, 8: u, 9: up, 10: Bsub. *)
Definition rule_application_equality:=make Rule[(pair_term (nc 14) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8);(Var 9)]));(ej (Var 0) (Var 1) (binary TApp (Var 6) (Var 8)) (binary TApp (Var 7) (Var 9)) (Var 10));(codes [(ej (Var 0) (Var 1) (Var 6) (Var 7) (binary TPi (Var 4) (Var 5)));(ej (Var 0) (Var 1) (Var 8) (Var 9) (Var 4))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Succ (Var 2));(Var 5)];invoke Scope[(Var 2);(Var 6)];invoke Scope[(Var 2);(Var 7)];invoke Scope[(Var 2);(Var 8)];invoke Scope[(Var 2);(Var 9)];invoke Substitute[Zero;(Var 8);(Var 5);(Var 10)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: t, 5: u, 6: A, 7: B, 8: a, 9: avalue. *)
Definition rule_equality_conversion:=make Rule[(pair_term (nc 15) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8)]));(ej (Var 0) (Var 1) (Var 4) (Var 5) (Var 7));(codes [(ej (Var 0) (Var 1) (Var 4) (Var 5) (Var 6));(ej (Var 0) (Var 1) (Var 6) (Var 7) (unary TSort (Var 8)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Var 2);(Var 6)];invoke Scope[(Var 2);(Var 7)];invoke Natural[(Var 8);(Var 9)]]
 [].
Definition rules:=[rule_empty;rule_extend;rule_sort;rule_variable;rule_product;rule_lambda;rule_application;rule_conversion;rule_reflexivity;rule_symmetry;rule_transitivity;rule_beta;rule_product_equality;rule_lambda_equality;rule_application_equality;rule_equality_conversion].
Definition primitives:=[positive_one;positive_even;positive_odd;natural_zero;natural_positive;scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application;context_empty;context_extend;shift_sort;shift_below;shift_above;shift_binder TPi;shift_binder TLam;shift_application;subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application;lookup_zero;lookup_successor;maximum_left;maximum_right].
Definition all_tags:=[NZero;POne;PEven;POdd;TSort;TVar;TPi;TLam;TApp;SContract;SPiLeft;SPiRight;SLamLeft;SLamRight;SAppLeft;SAppRight;ERefl;EReduce;ESym;ETrans;CSort;CVar;CProduct;CAbstraction;CApplication;CConversion;GEmpty;GExtend;Input].
Definition program:=[tree_node;children_nil;children_cons;binary_pair;code_bridge;proof_query;bottom_query]++map binary_atom all_tags++primitives++rules.
Theorem program_clause_count:length program=81.
Proof. reflexivity. Qed.
End ArithmeticCheckerRules.
Print Assumptions ArithmeticCheckerRules.program_clause_count.
