(** The private observer checks the subject, environment and index. This
    independent finite table charges the very same result token and written
    witness. Scope/Context compute mass. Tree/Children return mass and cost. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Export StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornConstruction
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticPositiveClosureSyntax ArithmeticPositiveActions
 ArithmeticFiniteLeastRelation ArithmeticFiniteSetActions ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallArguments ArithmeticDiscreteOrder ArithmeticFactTransport.
From PTSrk.FiniteObservations Require ObservationProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition env := nat -> term.
Definition mv G J f := forall A,derives G A -> derives J(rename_formula f A).
Definition act f (a:env) i := rename_term f (a i).
Definition query := (opcode * list term)%type.
Definition request (q:query):=invoke (fst q) (snd q).
Definition ask (H V:term) (q:query):=fact H (Succ V) (fst q) (snd q).
Definition fm (tree:bool) q p :query := (if tree then Scope else Context,[q;p]).
Definition wt (tree:bool) q d p k :query := (if tree then Tree else Children,[q;d;p;k]).
Definition mass_arrow x p := Succ (Add x p).
Definition cost_app p h j := Add p (Add h j).
Inductive instruction := ground | arrow | empty | cons | sort_leaf | var_leaf | lambda | application | no_args | more_args.
Definition rules := [ground;arrow;empty;cons;sort_leaf;var_leaf;lambda;application;no_args;more_args].
Definition slot i:=match i with ground=>0|arrow=>1|empty=>2|cons=>3|sort_leaf=>4|var_leaf=>5|lambda=>6|application=>7|no_args=>8|more_args=>9 end.
Definition output i (v:env) := match i with
 | ground=>fm true (atom NZero) (Succ Zero)
 | arrow=>fm true (pair_term (v 0)(v 1)) (mass_arrow (v 2)(v 3))
 | empty=>fm false (atom GEmpty) Zero
 | cons=>fm false (pair_term (v 0)(v 1)) (Add (v 2)(v 3))
 | sort_leaf=>wt true (atom NZero) (atom CSort) (Succ Zero) (Succ Zero)
 | var_leaf=>wt true (v 0) (atom CVar) (v 1) (v 1)
 | lambda=>let p:=mass_arrow (v 3)(v 4) in wt true (pair_term (v 0)(v 1)) (unary CAbstraction (v 2)) p (Add p (v 5))
 | application=>wt true (v 0) (pair_term (v 1)(pair_term (v 2)(v 3))) (v 4) (cost_app (v 4)(v 6)(v 7))
 | no_args=>wt false (atom GEmpty) (atom GEmpty) Zero Zero
 | more_args=>wt false (pair_term (v 0)(v 1)) (pair_term (v 2)(v 3)) (Add (v 4)(v 5)) (Add (v 6)(v 7))
 end.
Definition children i (v:env) := match i with
 | arrow=>[fm false (v 0)(v 2);fm true (v 1)(v 3)]
 | cons=>[fm true (v 0)(v 2);fm false (v 1)(v 3)]
 | var_leaf=>[fm true (v 0)(v 1)]
 | lambda=>[fm false (v 0)(v 3);wt true (v 1)(v 2)(v 4)(v 5)]
 | application=>[fm true (v 0)(v 4);wt true (pair_term (v 1)(v 0))(v 2)(mass_arrow (v 5)(v 4))(v 6);
                 wt false (v 1)(v 3)(v 5)(v 7)]
 | more_args=>[wt true (v 0)(v 2)(v 4)(v 6);wt false (v 1)(v 3)(v 5)(v 7)]
 | _=>[] end.
Definition clause i:=let q:=output i Var in let cs:=children i Var in
 ArithmeticRelativeHornSyntax.Rule (make (fst q)(snd q)(map request cs)[]) (length cs).
Definition program:=map clause rules.
Definition model V H:=ArithmeticPositiveClosureSyntax.least (operator program (shift_term V) (shift_term Zero) (shift_term Zero)) H (Succ V).
Lemma build G V:derives G(BEx (ArithmeticFiniteSetActions.capacity(Succ V))(model (shift_term V)(Var 0))).
Proof. pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator program (shift_term V) (shift_term Zero) (shift_term Zero))
 (Succ V)(operator_bounded _ _ _ _)) as D;unfold model,ArithmeticPositiveActions.insert in *;
 rewrite ArithmeticRelativeHornActions.operator_rename in D;exact D. Qed.
Lemma model_ren V H f:rename_formula f(model V H)=model(rename_term f V)(rename_term f H).
Proof. unfold model;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Fixpoint facts G V H qs :Type:=match qs with []=>unit |q::tail=>(derives G(ask H V q)*facts G V H tail)%type end.
Lemma values G V H qs (P:facts G V H qs):derives G
 (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate H (Succ V))(map request qs)).
Proof. induction qs as [|q qs IH];cbn [map ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas];
 [apply eq_reflexivity|rewrite ArithmeticHornInstanceSyntax.predicate_inst;apply and_intro;[exact(fst P)|exact(IH(snd P))]]. Qed.
Lemma install G V H i a (M:derives G(model V H)) (B:forall j,derives G(Le(a j)V))
 (C:facts G V H (children i a)) (pay:derives G(Le(request(output i a)) V)): derives G(ask H V(output i a)).
Proof.
 eapply(ArithmeticRelativeHornConstruction.instance G program (clause i)(slot i) V Zero Zero H (Succ V) a);
 [destruct i;reflexivity|exact M|intros;apply B|destruct i;apply eq_reflexivity|destruct i;apply eq_reflexivity|
 |destruct i;apply eq_reflexivity|apply ArithmeticSuccessorDeductions.successor_monotone,pay].
 pose proof(values _ _ _ _ C) as D;destruct i;exact D.
Qed.
Definition accepted V H U K (tag:bool) a E t q d p k :=
 And (fact H(Succ V)(if tag then Tree else Children)[a;E;t;q;d]) (ask K U(wt tag q d p k)).
Print Assumptions build.
Print Assumptions install.
