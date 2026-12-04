(** A relative Horn graph for the literal inverse walk. The two accumulator
    fields are threaded right to left, so the output has source visitation order.
    Only a selected variable writes an entry. Its incoming proof is copied whole. *)
From Stdlib Require Import Lists.List Lia.
From ManuscriptObservationCost Require Import CostProgram.
From PTSrk.SelfConsistency Require Import ArithmeticRelativeHornConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition row (tree:bool) k b q d xs ds ys es e : query :=
 (if tree then Tree else Children,[k;b;q;d;xs;ds;ys;es;e]).
Inductive instruction := sort | below | selected | above | abstraction | application | nil_args | cons_args.
Definition rules := [sort;below;selected;above;abstraction;application;nil_args;cons_args].
Definition slot i := match i with sort=>0|below=>1|selected=>2|above=>3|abstraction=>4|application=>5|nil_args=>6|cons_args=>7 end.
Local Abbreviation cv := (atom CVar).
Local Abbreviation nilc := (atom GEmpty).
Definition output i (v:env) :=
 let k:=v 0 in let b:=v 1 in let q:=v 2 in let d:=v 3 in
 let xs:=v 4 in let ds:=v 5 in let ys:=v 6 in let es:=v 7 in
 match i with
 | sort => row true k (unary TSort b) q d xs ds xs ds d
 | below | above => row true k (unary TVar b) q d xs ds xs ds d
 | selected => row true k (unary TVar b) q d xs ds (pair_term q xs) (pair_term d ds) cv
 | abstraction => row true k (binary TLam (v 9) b) (pair_term (v 8) q)
     (unary CAbstraction d) xs ds ys es (unary CAbstraction (v 10))
 | application => row true k (binary TApp b (v 9)) q (pair_term (v 8) (pair_term d (v 10)))
     xs ds ys es (pair_term (v 8) (pair_term (v 11) (v 12)))
 | nil_args => row false k b nilc nilc xs ds xs ds nilc
 | cons_args => row false k b (pair_term q (v 8)) (pair_term d (v 10)) xs ds ys es (pair_term (v 11) (v 12))
 end.
Definition children i (v:env) :=
 let k:=v 0 in let b:=v 1 in let q:=v 2 in let d:=v 3 in
 let xs:=v 4 in let ds:=v 5 in let ys:=v 6 in let es:=v 7 in
 let dom:=v 8 in let mid:=v 13 in let paid:=v 14 in
 match i with
 | abstraction => [row true (Succ k) b q d xs ds ys es (v 10)]
 | application => [row false k (v 9) dom (v 10) xs ds mid paid (v 12);
                   row true k b (pair_term dom q) d mid paid ys es (v 11)]
 | cons_args => [row false k b dom (v 10) xs ds mid paid (v 12);
                 row true k b q d mid paid ys es (v 11)]
 | _ => []
 end.
Definition original i (v:env) :list query := match i with
 | below => [(Natural,[v 1;v 8])]
 | selected => [(Natural,[v 1;v 0])]
 | above => [(Natural,[v 1;Succ (v 8)])]
 | _ => [] end.
Definition tests i (v:env) := match i with
 | below => [LessEq (Succ (v 8)) (v 0)]
 | above => [LessEq (v 0) (v 8)]
 | _ => [] end.
Definition condition i (v:env) := match i with
 | below => Le (Succ (v 8)) (v 0)
 | above => Le (v 0) (v 8)
 | _ => Eq Zero Zero end.
Definition clause i:=let q:=output i Var in let cs:=children i Var in
 Rule (make (fst q) (snd q) (map request cs ++ map request (original i Var)) (tests i Var)) (length cs).
Definition program:=map clause rules.
Definition model V R W H:=ArithmeticPositiveClosureSyntax.least
 (operator program (shift_term V) (shift_term R) (shift_term (Succ W))) H (Succ V).
Lemma build G V R W:derives G(BEx (ArithmeticFiniteSetActions.capacity(Succ V))
 (model (shift_term V) (shift_term R) (shift_term W) (Var 0))).
Proof. pose proof (ArithmeticFiniteLeastRelation.construct_least G
 (operator program (shift_term V) (shift_term R) (shift_term (Succ W)))
 (Succ V)(operator_bounded _ _ _ _)) as D;unfold model,ArithmeticPositiveActions.insert in *;
 rewrite ArithmeticRelativeHornActions.operator_rename in D;exact D. Qed.
Lemma model_ren V R W H f:rename_formula f(model V R W H)=
 model(rename_term f V)(rename_term f R)(rename_term f W)(rename_term f H).
Proof. unfold model;rewrite ArithmeticPositiveClosureSyntax.least_rename,operator_rename;reflexivity. Qed.
Lemma install G V R W H i a (M:derives G(model V R W H))
 (B:forall j,derives G(Le(a j)V)) (C:facts G V H (children i a))
 (D:facts G W R (original i a)) (T:derives G(condition i a))
 (pay:derives G(Le(request(output i a)) V)): derives G(ask H V(output i a)).
Proof.
 eapply(ArithmeticRelativeHornConstruction.instance G program (clause i)(slot i) V R (Succ W) H (Succ V) a);
 [destruct i;reflexivity|exact M|intros;apply B|destruct i;apply eq_reflexivity|
 destruct i;first [apply eq_reflexivity|apply and_intro;[exact T|apply eq_reflexivity]]|
 pose proof(CostProgram.values _ _ _ _ C) as F;destruct i;exact F|
 pose proof(CostProgram.values _ _ _ _ D) as F;destruct i;exact F|
 apply ArithmeticSuccessorDeductions.successor_monotone,pay].
Qed.
Print Assumptions build.
Print Assumptions install.
