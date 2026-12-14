(** Join the two physical selector evaluations across an arbitrary signed
    equality, including symmetry and transitivity at converted heads. All
    joins are stored in the named final receiver. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticFormulaActions
 ArithmeticSuccessorDeductions ArithmeticPositiveMonotonicity ArithmeticRelativeModelCarrier.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require Import AgreementApplicationBudget AgreementApplicationResult AgreementApplication AgreementSelectorPath AgreementSelectorStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Definition witness V H n s t:=BEx V(row(sh V)(sh H)(sh n)(Var 0)(sh s)(sh t)).
Lemma witness_ren V H n s t f:rename_formula f(witness V H n s t)=witness(rn f V)(rn f H)(rn f n)(rn f s)(rn f t).
Proof. unfold witness,BEx;cbn [rename_formula];rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Definition seal G V H n e s t (p:derives G(row V H n e s t)):derives G(witness V H n s t).
Proof. apply(ex_intro _ _ e);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite row_sub;cbn [subst_term replace_zero];
 rewrite !ArithmeticEquality.instantiate_shift_term. apply and_intro;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 1 p)|exact p]. Qed.
Definition inclusion G V K L Q R m (le:derives G(Le V L))(M:derives G(TypingProgram.model V R m K))(N:derives G(TypingProgram.model L R m Q)):
 derives G(ArithmeticPositiveMonotonicity.included K Q(Succ V)).
Proof. eapply(ArithmeticRelativeModelCarrier.included_models G TypingProgram.program);[exact le|apply reflexive|
 unfold ArithmeticPositiveMonotonicity.included;apply all_intro,imp_intro,imp_intro,imp_intro,here|exact M|exact N]. Qed.
Definition relocate G L Q V K n s t e (le:derives G(Le V L))(inc:derives G(ArithmeticPositiveMonotonicity.included K Q(Succ V)))
 (p:derives G(row V K n e s t)):paid G L Q V 0 Tree n s t.
Proof. exists e;split;[|apply ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ p)].
 apply and_intro;[eapply transitive;[exact(and_left _ _ _ p)|apply ArithmeticSuccessorDeductions.successor_monotone,le]|
 eapply ArithmeticPositiveMonotonicity.use_included;[exact inc|exact(and_left _ _ _ p)|exact(and_right _ _ _ p)]]. Defined.
Definition middle G V K L Q R m n s t u v e d k
 (M:derives G(TypingProgram.model V R m K))(N:derives G(TypingProgram.model L R m Q))(room:derives G(Le(tier 3 V)L))
 (left:derives G(row V K n e s u))(eqs:derives G(row V K n d s t))(right:derives G(row V K n k t v)):
 derives G(witness L Q n u v).
Proof.
 pose(le:=transitive _ _ _ _ (tiers G V 0 3 ltac:(lia))room).
 pose(inc:=inclusion _ _ _ _ _ _ _ le M N).
 pose(move:=fun s t e=>relocate G L Q V K n s t e le inc).
 pose(l:=reverse G V R m L Q n 3 N room 0 _ _ ltac:(lia)(move _ _ _ left)).
 pose(j:=join_at G V R m L Q n 3 N room).
 destruct(j 2 0 _ _ _ ltac:(cbn;lia)(j 1 0 _ _ _ ltac:(cbn;lia) l (move _ _ _ eqs))(move _ _ _ right))as [w [r b]].
 exact(seal _ _ _ _ _ _ _ r).
Qed.
Lemma tier_ren j t f:rn f(tier j t)=tier j(rn f t).
Proof. induction j;cbn [tier];[reflexivity|unfold Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename,IHj;reflexivity]. Qed.
Theorem selected G S H R W V K L Q side n e s t u v j k
 (old:derives G(TypingProgram.model S R(Succ W)H))(M:derives G(TypingProgram.model V R(Succ W)K))
 (N:derives G(TypingProgram.model L R(Succ W)Q))(raw:derives G(model W R(Succ W)))
 (le:derives G(Le S V))(orig_room:derives G(Le(Workspace.price(Add S side))W))
 (room:derives G(Le(receiver(capacity(Workspace.price(Add S side))S))V))(last:derives G(Le(tier 3 V)L))
 (tree:derives G(row S H n e s t))(sc:derives G(scope R W n side))
 (left:paid G V K W j Tree n(ap s side)u)(right:paid G V K W k Tree n(ap t side)v):
 derives G(witness L Q n u v).
Proof.
 destruct left as [el [l lb]],right as [er [r rb]].
 pose(d:=congruence G false S H R W V K side n e s t old M raw le orig_room room tree sc).
 eapply(take _ _ _ _ _ _ _ _ _ d);intros J f w mv cost eqs;rewrite witness_ren.
 pose proof(mv _ M)as mm;pose proof(mv _ N)as nn;rewrite model_ren in mm,nn.
 pose proof(mv _ last)as space;cbn [rename_formula] in space;rewrite tier_ren in space.
 change (derives G(row V K n el(ap s side)u)) in l;change (derives G(row V K n er(ap t side)v)) in r.
 pose proof(mv _ l)as pl;pose proof(mv _ r)as pr;rewrite row_ren in pl,pr.
 exact(middle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm nn space pl eqs pr).
Qed.
Print Assumptions selected.
