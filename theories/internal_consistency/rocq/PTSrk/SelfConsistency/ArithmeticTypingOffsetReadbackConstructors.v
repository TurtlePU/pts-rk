(** Eliminate newly bounded readback certificates around the literal typing constructors. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning StructuralCodes ArithmeticBinaryConstructors ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticAuxiliaryTypingConstructors.
Module ArithmeticTypingOffsetReadbackConstructors.
Import ListNotations ArithmeticArgumentPruning.ArithmeticArgumentPruning StructuralCodes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.
Definition readback C W T n t u:=BEx C (fact (shift_term T) (Succ (shift_term W)) ReadN
 [shift_term n;shift_term t;Var 0;shift_term u]).
Lemma readback_rename C W T n t u f : rename_formula f (readback C W T n t u)=
 readback (rename_term f C) (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold readback,BEx;cbn [rename_formula];rewrite fact_rename;
 cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Ltac lift_premise H P :=
 pose proof (renaming _ _ Datatypes.S H) as P;
 repeat rewrite ?model_rename,?fact_rename,?ArithmeticCheckerFacts.fact_rename,?readback_rename in P;
 cbn [rename_formula map rename_term] in P;
 unfold query in P;repeat rewrite ?invoke_rename,?binary_rename,?unary_rename in P;cbn [map rename_term] in P.
Definition product G V W R T n D Ann B A d a av b bv c cv (HM:derives G (model W R (Succ V) T (Succ W)))
  (HVW:derives G (Le V W))
  (HAnn:derives G (fact T (Succ W) Typing [n;D;Ann;unary TSort a]))
  (HR:derives G (readback d W T n Ann A))
  (HB:derives G (fact T (Succ W) Typing [Succ n;binary GExtend D A;B;unary TSort b]))
  (HA:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [a;av]))
  (HC:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [b;bv]))
  (HN:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [c;cv]))
  (HX:derives G (ArithmeticCheckerFacts.fact R (Succ V) Maximum [Succ av;bv;cv]))
  (HW:derives G (Le (query Typing [n;D;binary TPi Ann B;unary TSort c]) W)) :
  derives G (fact T (Succ W) Typing [n;D;binary TPi Ann B;unary TSort c]).
Proof.
 lift_premise HM PHM.
 lift_premise HVW PHVW.
 lift_premise HAnn PHAnn.
 lift_premise HB PHB.
 lift_premise HA PHA.
 lift_premise HC PHC.
 lift_premise HN PHN.
 lift_premise HX PHX.
 lift_premise HW PHW.
 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term];repeat rewrite ?binary_rename,?unary_rename.
 eapply ArithmeticAuxiliaryTypingConstructors.product.
 - apply under;exact PHM.
 - apply under;exact PHVW.
 - apply under;exact PHAnn.
 - eapply and_right;apply here.
 - apply under;exact PHB.
 - apply under;exact PHA.
 - apply under;exact PHC.
 - apply under;exact PHN.
 - apply under;exact PHX.
 - apply under;exact PHW.
Defined.
Definition lambda G V W R T n D Ann t A B d a av b bv (HM:derives G (model W R (Succ V) T (Succ W)))
  (HVW:derives G (Le V W))
  (HAnn:derives G (fact T (Succ W) Typing [n;D;Ann;unary TSort a]))
  (HR:derives G (readback d W T n Ann A))
  (HA:derives G (fact T (Succ W) Typing [n;D;A;unary TSort a]))
  (HB:derives G (fact T (Succ W) Typing [Succ n;binary GExtend D A;B;unary TSort b]))
  (HN:derives G (fact T (Succ W) Normal [Succ n;B]))
  (HT:derives G (fact T (Succ W) Typing [Succ n;binary GExtend D A;t;B]))
  (HNa:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [a;av]))
  (HNb:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [b;bv]))
  (HW:derives G (Le (query Typing [n;D;binary TLam Ann t;binary TPi A B]) W)) :
  derives G (fact T (Succ W) Typing [n;D;binary TLam Ann t;binary TPi A B]).
Proof.
 lift_premise HM PHM.
 lift_premise HVW PHVW.
 lift_premise HAnn PHAnn.
 lift_premise HA PHA.
 lift_premise HB PHB.
 lift_premise HN PHN.
 lift_premise HT PHT.
 lift_premise HNa PHNa.
 lift_premise HNb PHNb.
 lift_premise HW PHW.
 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term];repeat rewrite ?binary_rename,?unary_rename.
 eapply ArithmeticAuxiliaryTypingConstructors.lambda.
 - apply under;exact PHM.
 - apply under;exact PHVW.
 - apply under;exact PHAnn.
 - eapply and_right;apply here.
 - apply under;exact PHA.
 - apply under;exact PHB.
 - apply under;exact PHN.
 - apply under;exact PHT.
 - apply under;exact PHNa.
 - apply under;exact PHNb.
 - apply under;exact PHW.
Defined.
Definition application_output G V W R T n D f u A B C du U a av b bv dc s (HM:derives G (model W R (Succ V) T (Succ W)))
  (HVW:derives G (Le V W))
  (HF:derives G (fact T (Succ W) Typing [n;D;f;binary TPi A B]))
  (HU:derives G (fact T (Succ W) Typing [n;D;u;A]))
  (HUN:derives G (fact T (Succ W) Typing [n;D;U;A]))
  (HA:derives G (fact T (Succ W) Typing [n;D;A;unary TSort a]))
  (HB:derives G (fact T (Succ W) Typing [Succ n;binary GExtend D A;B;unary TSort b]))
  (HC:derives G (fact T (Succ W) Typing [n;D;C;unary TSort b]))
  (HN:derives G (fact T (Succ W) Normal [n;C]))
  (HR:derives G (fact T (Succ W) ReadN [n;u;du;U]))
  (HS:derives G (readback dc W T n s C))
  (HNa:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [a;av]))
  (HNb:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [b;bv]))
  (HSub:derives G (ArithmeticCheckerFacts.fact R (Succ V) Substitute [Zero;U;B;s]))
  (HW:derives G (Le (query Typing [n;D;binary TApp f u;C]) W)) :
  derives G (fact T (Succ W) Typing [n;D;binary TApp f u;C]).
Proof.
 lift_premise HM PHM.
 lift_premise HVW PHVW.
 lift_premise HF PHF.
 lift_premise HU PHU.
 lift_premise HUN PHUN.
 lift_premise HA PHA.
 lift_premise HB PHB.
 lift_premise HC PHC.
 lift_premise HN PHN.
 lift_premise HR PHR.
 lift_premise HNa PHNa.
 lift_premise HNb PHNb.
 lift_premise HSub PHSub.
 lift_premise HW PHW.
 eapply ex_elim;[exact HS|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term];repeat rewrite ?binary_rename,?unary_rename.
 eapply ArithmeticAuxiliaryTypingConstructors.application.
 - apply under;exact PHM.
 - apply under;exact PHVW.
 - apply under;exact PHF.
 - apply under;exact PHU.
 - apply under;exact PHUN.
 - apply under;exact PHA.
 - apply under;exact PHB.
 - apply under;exact PHC.
 - apply under;exact PHN.
 - apply under;exact PHR.
 - eapply and_right;apply here.
 - apply under;exact PHNa.
 - apply under;exact PHNb.
 - apply under;exact PHSub.
 - apply under;exact PHW.
Defined.
Definition application G V W R T n D f u A B C du U a av b bv dc s (HM:derives G (model W R (Succ V) T (Succ W)))
  (HVW:derives G (Le V W))
  (HF:derives G (fact T (Succ W) Typing [n;D;f;binary TPi A B]))
  (HU:derives G (fact T (Succ W) Typing [n;D;u;A]))
  (HUN:derives G (fact T (Succ W) Typing [n;D;U;A]))
  (HA:derives G (fact T (Succ W) Typing [n;D;A;unary TSort a]))
  (HB:derives G (fact T (Succ W) Typing [Succ n;binary GExtend D A;B;unary TSort b]))
  (HC:derives G (fact T (Succ W) Typing [n;D;C;unary TSort b]))
  (HN:derives G (fact T (Succ W) Normal [n;C]))
  (HR:derives G (readback du W T n u U))
  (HS:derives G (readback dc W T n s C))
  (HNa:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [a;av]))
  (HNb:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [b;bv]))
  (HSub:derives G (ArithmeticCheckerFacts.fact R (Succ V) Substitute [Zero;U;B;s]))
  (HW:derives G (Le (query Typing [n;D;binary TApp f u;C]) W)) :
  derives G (fact T (Succ W) Typing [n;D;binary TApp f u;C]).
Proof.
 lift_premise HM PHM.
 lift_premise HVW PHVW.
 lift_premise HF PHF.
 lift_premise HU PHU.
 lift_premise HUN PHUN.
 lift_premise HA PHA.
 lift_premise HB PHB.
 lift_premise HC PHC.
 lift_premise HN PHN.
 lift_premise HS PHS.
 lift_premise HNa PHNa.
 lift_premise HNb PHNb.
 lift_premise HSub PHSub.
 lift_premise HW PHW.
 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term];repeat rewrite ?binary_rename,?unary_rename.
 eapply application_output.
 - apply under;exact PHM.
 - apply under;exact PHVW.
 - apply under;exact PHF.
 - apply under;exact PHU.
 - apply under;exact PHUN.
 - apply under;exact PHA.
 - apply under;exact PHB.
 - apply under;exact PHC.
 - apply under;exact PHN.
 - eapply and_right;apply here.
 - apply under;exact PHS.
 - apply under;exact PHNa.
 - apply under;exact PHNb.
 - apply under;exact PHSub.
 - apply under;exact PHW.
Defined.
End ArithmeticTypingOffsetReadbackConstructors.
Print Assumptions ArithmeticTypingOffsetReadbackConstructors.product.
Print Assumptions ArithmeticTypingOffsetReadbackConstructors.lambda.
Print Assumptions ArithmeticTypingOffsetReadbackConstructors.application_output.
Print Assumptions ArithmeticTypingOffsetReadbackConstructors.application.
