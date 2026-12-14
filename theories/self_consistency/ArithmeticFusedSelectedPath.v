(** A single finite EA relation contains the subterm paths of every
    bounded marked source. A path fixes its original context, term and
    stamp. A body edge extends the local context and increments the
    cutoff; annotations and applications preserve both. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticStructuralCallBounds
 ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments
 ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticFiniteLeastRelation ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
 ArithmeticRelativeHornConstruction ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticSelectedStampViews.
Module ArithmeticFusedSelectedPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation app:=(binary TApp). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation tag:=ArithmeticSelectedStampViews.btag. Local Abbreviation xt:=(binary GExtend).
Definition args (D t l E k x a:term):=[D;t;l;E;k;x;a].
Definition key D t l E k x a:=invoke Context(args D t l E k x a).
Definition reached Z V D t l E k x a:=ArithmeticCheckerFacts.fact Z(Succ V)Context(args D t l E k x a).
Definition capacity V:=key V V V V V V V.
Inductive edge:=Root | Application (operand:bool) | Binder (lambda body:bool).
Definition previous q (s:fs):=let K:=key(s 0)(s 1)(s 2)(s 3)(s 4) in
 match q with Root=>[]|Application _=>[K(app(s 5)(s 6))(stamp(s 9)(s 7)(s 8))]
 |Binder lam _=>[K(binary(tag lam)(s 5)(s 6))(bind(s 9)(s 10)(s 7)(s 8))] end.
Definition result q (s:fs):=let K:=key(s 0)(s 1)(s 2) in
 match q with Root=>K(s 0)Zero(s 1)(s 2)
 |Application side=>if side then K(s 3)(s 4)(s 6)(s 8) else K(s 3)(s 4)(s 5)(s 7)
 |Binder _ side=>if side then K(xt(s 3)(s 5))(Succ(s 4))(s 6)(s 8) else K(s 3)(s 4)(s 5)(s 7) end.
Definition rule q:=Rule {|head:=result q Var;premises:=previous q Var;guards:=[]|}(match q with Root=>0|_=>1 end).
Definition edges:=[Root;Application false;Application true;Binder false false;Binder false true;Binder true false;Binder true true].
Definition program:=map rule edges.
Definition index q:=match q with Root=>0|Application false=>1|Application true=>2|Binder false false=>3|Binder false true=>4|Binder true false=>5|Binder true true=>6 end.
Definition arity q:=local_count(body(rule q)).
Definition model V Z:=least(operator program(shift_term V)(shift_term Zero)(shift_term Zero))Z(Succ V).
Lemma model_ren V Z f:rename_formula f(model V Z)=model(rn f V)(rn f Z).
Proof. unfold model;rewrite least_rename,(operator_rename program V Zero Zero f);reflexivity. Qed.
Lemma model_sub V Z f:subst_formula f(model V Z)=model(st f V)(st f Z).
Proof. unfold model;rewrite ArithmeticLeastModelSubstitution.least_subst,(ArithmeticHornModelSubstitution.relative_operator_subst program V Zero Zero f);reflexivity. Qed.
Lemma reached_ren Z V D t l E k x a f:rename_formula f(reached Z V D t l E k x a)=reached(rn f Z)(rn f V)(rn f D)(rn f t)(rn f l)(rn f E)(rn f k)(rn f x)(rn f a).
Proof. unfold reached;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma reached_sub Z V D t l E k x a f:subst_formula f(reached Z V D t l E k x a)=reached(st f Z)(st f V)(st f D)(st f t)(st f l)(st f E)(st f k)(st f x)(st f a).
Proof. unfold reached;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Theorem fresh G V:derives G(BEx(ArithmeticFiniteSetActions.capacity(Succ V))(model(shift_term V)(Var 0))).
Proof.
 pose proof(ArithmeticFiniteLeastRelation.construct_least G(operator program(shift_term V)(shift_term Zero)(shift_term Zero))(Succ V)(operator_bounded _ _ _ _))as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite(operator_rename program V Zero Zero S)in H;exact H.
Qed.
Definition before G Z V q (s:fs):Type:=match q with Root=>unit
 |Application _=>derives G(reached Z V(s 0)(s 1)(s 2)(s 3)(s 4)(app(s 5)(s 6))(stamp(s 9)(s 7)(s 8)))
 |Binder lam _=>derives G(reached Z V(s 0)(s 1)(s 2)(s 3)(s 4)(binary(tag lam)(s 5)(s 6))(bind(s 9)(s 10)(s 7)(s 8)))end.
Definition install G V Z q (s:fs) (M:derives G(model V Z))(rooms:forall h,h<arity q->derives G(Le(s h)V))
 (bound:derives G(Le(result q s)V))(parent:before G Z V q s):derives G(And(Le(Succ(result q s))(Succ V))(ArithmeticFiniteComprehension.member Z(result q s))).
Proof.
 eapply(instance G program(rule q)(index q)V Zero Zero Z(Succ V)s(result q s));
 [destruct q as [|[]|[][]];reflexivity|exact M|exact rooms|destruct q as [|[]|[][]];apply eq_reflexivity|destruct q as [|[]|[][]];apply eq_reflexivity|
 |destruct q as [|[]|[][]];apply eq_reflexivity|apply ArithmeticSuccessorDeductions.successor_monotone;exact bound].
 destruct q as [|side|lam side];[apply eq_reflexivity| |].
 - destruct side;change(derives G(And(inst(key(s 0)(s 1)(s 2)(s 3)(s 4)(app(s 5)(s 6))(stamp(s 9)(s 7)(s 8)))(predicate Z(Succ V)))(Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact parent|apply eq_reflexivity|exact parent|apply eq_reflexivity].
 - destruct lam,side.
   all:match type of parent with before _ _ _ (Binder ?bit _) _=>change(derives G(And(inst(key(s 0)(s 1)(s 2)(s 3)(s 4)(binary(tag bit)(s 5)(s 6))(bind(s 9)(s 10)(s 7)(s 8)))(predicate Z(Succ V)))(Eq Zero Zero)))end;
   rewrite predicate_inst;apply and_intro;[exact parent|apply eq_reflexivity].
Qed.
End ArithmeticFusedSelectedPath.
Print Assumptions ArithmeticFusedSelectedPath.fresh.
Print Assumptions ArithmeticFusedSelectedPath.install.
