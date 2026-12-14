(** A finite origin relation for one stamped occurrence. Its action word
    records every common substitution and pass; the same word can be
    replayed on two distinct subterms in the same declaration context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticFiniteLeastRelation ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornConstruction ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticHornProofs ArithmeticTableAppend ArithmeticStampCopyProgram ArithmeticLiftedPassProgram ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceRoutes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticHornClosureLaws.ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornProofs.ArithmeticHornProofs ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Definition query b d w m t l n u a:=invoke Tree [b;d;w;m;t;l;n;u;a].
Definition track (p:fs) b d w m t l n u a:=ArithmeticCheckerFacts.fact (p 1)(Succ(p 0)) Tree [b;d;w;m;t;l;n;u;a].
Definition code k x z:=Succ (invoke Substitute [k;x;z]).
Definition append b d w k x z:=ArithmeticTableAppend.append w b d (code k x z).
Inductive kind:=Start|Sweep|Copy.
Definition arguments k (s:fs):=match k with
 |Start=>[s 0;Zero;Zero;s 3;s 4;s 5;s 3;s 4;s 5]
 |Sweep=>[s 0;Succ(s 1);s 2;s 3;s 4;s 5;s 6;s 9;s 10]
 |Copy=>[s 0;Succ(s 1);append (s 0)(s 1)(s 2)(s 11)(s 12)(s 13);s 3;s 4;s 5;s 6;s 9;s 10] end.
Definition past k (s:fs):=query (s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(match k with Copy=>Succ(s 6)|_=>s 6 end)(s 7)(s 8).
Definition substitution (s:fs):=invoke Substitute [s 11;s 12;s 7;s 9].
Definition copied (s:fs):=ArithmeticStampCopyProgram.query (s 13)(s 11)(s 7)(s 8)(s 10).
Definition advanced (s:fs):=ArithmeticLiftedPassProgram.query (s 6)(s 7)(s 8)(s 9)(s 10).
Definition step k:=Rule {|head:=invoke Tree (arguments k Var);premises:=match k with Start=>[]|Sweep=>[past k Var;advanced Var]|Copy=>[past k Var;substitution Var;copied Var] end;
 guards:=match k with Copy=>[LessEq (Succ (code (Var 11)(Var 12)(Var 13)))(Exp (Var 0))]|_=>[] end|} (match k with Start=>0|Sweep=>1|Copy=>2 end).
Definition proxy:=let v:=invoke Substitute [Var 0;Var 1;Var 2;Var 3] in Rule {|head:=v;premises:=[v];guards:=[]|} 0.
Definition relation V R m C a H h:=Either (operator [proxy] (shift_term V)(shift_term R)(shift_term m))
 (Either (operator [step Copy] (shift_term V)(shift_term C)(shift_term a))(operator [step Start;step Sweep] (shift_term V)(shift_term H)(shift_term h))).
Definition model V R m C a H h Z:=least (relation V R m C a H h) Z (Succ V).
Definition tables (p:fs):=model (p 0)(p 2)(Succ(p 3))(p 4)(Succ(p 5))(p 6)(Succ(p 7))(p 1).
Lemma relation_ren V R m C a H h f:rename (lift_rename f)(relation V R m C a H h)=relation (rn f V)(rn f R)(rn f m)(rn f C)(rn f a)(rn f H)(rn f h).
Proof. unfold relation;cbn [rename];rewrite !operator_rename;reflexivity. Qed.
Lemma relation_sub V R m C a H h f:ArithmeticPositiveSyntax.substitute (lift_subst f)(relation V R m C a H h)=relation (st f V)(st f R)(st f m)(st f C)(st f a)(st f H)(st f h).
Proof. unfold relation;cbn [ArithmeticPositiveSyntax.substitute];rewrite !relative_operator_subst;reflexivity. Qed.
Lemma model_ren V R m C a H h Z f:rename_formula f (model V R m C a H h Z)=model (rn f V)(rn f R)(rn f m)(rn f C)(rn f a)(rn f H)(rn f h)(rn f Z).
Proof. unfold model;rewrite least_rename,relation_ren;reflexivity. Qed.
Lemma model_sub V R m C a H h Z f:subst_formula f (model V R m C a H h Z)=model (st f V)(st f R)(st f m)(st f C)(st f a)(st f H)(st f h)(st f Z).
Proof. unfold model;rewrite least_subst,relation_sub;reflexivity. Qed.
Lemma track_ren p b d w m t l n u a f:rename_formula f (track p b d w m t l n u a)=track (ren f p)(rn f b)(rn f d)(rn f w)(rn f m)(rn f t)(rn f l)(rn f n)(rn f u)(rn f a).
Proof. unfold track;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma track_sub p b d w m t l n u a f:subst_formula f (track p b d w m t l n u a)=track (sub f p)(st f b)(st f d)(st f w)(st f m)(st f t)(st f l)(st f n)(st f u)(st f a).
Proof. unfold track;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Theorem exists_model G V R m C a H h:derives G (BEx (capacity (Succ V))(model (shift_term V)(shift_term R)(shift_term m)(shift_term C)(shift_term a)(shift_term H)(shift_term h)(Var 0))).
Proof. eapply eq_rect_r;[apply (construct_least G (relation V R m C a H h)(Succ V));unfold relation;repeat constructor;apply operator_bounded|]. unfold ArithmeticPositiveActions.insert;rewrite relation_ren;reflexivity. Defined.
Definition branches (p:fs) op xs:=Or (program_at [proxy](p 0)(p 2)(Succ(p 3))(p 1)(Succ(p 0))(invoke op xs))
 (Or (program_at [step Copy](p 0)(p 4)(Succ(p 5))(p 1)(Succ(p 0))(invoke op xs))(program_at [step Start;step Sweep](p 0)(p 6)(Succ(p 7))(p 1)(Succ(p 0))(invoke op xs))).
Definition inside G p op xs (M:derives G (tables p))(B:derives G (Le (invoke op xs)(p 0)))(P:derives G (branches p op xs)):derives G (ArithmeticCheckerFacts.fact (p 1)(Succ(p 0)) op xs).
Proof. apply and_intro;[apply successor_monotone;exact B|];eapply imp_elim;[eapply use_closed;[eapply least_closed;exact M|apply successor_monotone;exact B]|]. unfold branches,program_at in P;rewrite !ArithmeticHornClosureLaws.instance_formula in P;exact P. Defined.
End ArithmeticOccurrenceRoutes.
Print Assumptions ArithmeticOccurrenceRoutes.exists_model.
