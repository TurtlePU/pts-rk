(** Read the two term actions and the actual lookup at a variable occurrence. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppView RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTreeDeductions
 ArithmeticTypedSourceApplicationRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation index_term:=(unary TVar).
Local Abbreviation image mode e w:=(CutSpine.act_term mode e(w 5)(w 4)).
Definition images mode e w (a:env) y:=
 And(Eq(a 0)(w 0))(And(Eq(a 1)(w 1))(And(Eq y(tj(w 2)(w 3)(w 16)(w 17)))
 (And(image mode e w(index_term(a 4))(w 16))(image mode e w(a 6)(w 17))))).
Theorem read G mode e w a y
 (syntax:derives G(CutFrames.syntax mode e w(RuleGraph.label RuleGraph.variable a)y)):
 derives G(images mode e w a y).
Proof.
 unfold CutFrames.syntax in syntax.
 eapply or_elim;[exact syntax| |eapply or_elim;[apply here| |]].
 all:match goal with |-derives (?p::?J) _=>pose(row:=here J p);pose(eq:=and_left _ _ _ row)end.
 - apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ CVar GEmpty);[discriminate|exact eq].
 - destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ (a 0)(a 1)(index_term(a 4))(a 6)
    (w 0)(w 1)(w 13)(w 14)eq)as [d [ctx [subject ty]]].
   pose(r:=and_right _ _ _ row);pose(values:=and_right _ _ _ r).
   exact(and_intro _ _ _ d(and_intro _ _ _ ctx(and_intro _ _ _ (and_left _ _ _ r)
     (and_intro _ _ _(CutAppView.left _ _ _ _ _ _ _ subject(and_left _ _ _ values))
                    (CutAppView.left _ _ _ _ _ _ _ ty(and_right _ _ _ values)))))).
 - apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ CVar ERefl);[discriminate|exact eq].
Qed.
Definition guard W R(a:env):=And(fact R(Succ W)Natural[a 0;a 2])
 (And(fact R(Succ W)Context[a 2;a 1])(And(fact R(Succ W)Natural[a 4;a 5])
 (fact R(Succ W)Lookup[a 1;a 5;a 6]))).
Lemma original G W R a (h:derives G(RuleGraph.guard W R RuleGraph.variable a)):derives G(guard W R a).
Proof.
 unfold RuleGraph.guard in h;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_variable
  make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in h.
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h;cbn [map subst_term]in h.
 unfold guard;apply and_intro;[|apply and_intro;[|apply and_intro]];repeat first[exact(and_left _ _ _ h)|let r:=fresh in pose proof(and_right _ _ _ h)as r;clear h;rename r into h].
Qed.
Print Assumptions read.
Print Assumptions original.
