(** Every funded occurrence route beginning at the specified lambda has a
    lambda endpoint with the original two stored header grades. Its two
    component routes are recovered by bounded induction on the action count. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticFactTransport ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticTableAppend ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteInversion ArithmeticRetainedRouteSyntax ArithmeticRetainedRouteOperations ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRetainedRouteDescent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRetainedRouteSyntax.ArithmeticRetainedRouteSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation ab:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation K:=ArithmeticOccurrenceRoutes.kind.
Local Abbreviation Start:=ArithmeticOccurrenceRoutes.Start.
Local Abbreviation Sweep:=ArithmeticOccurrenceRoutes.Sweep.
Local Abbreviation Copy:=ArithmeticOccurrenceRoutes.Copy.
Local Abbreviation data:=ArithmeticOccurrenceRouteInversion.data.
Local Abbreviation coords:=ArithmeticOccurrenceRoutes.arguments.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let q:=constr:(and_right _ _ _ A) in get q].
Lemma inst_output p d w n u a t:inst t (output (ren S p) d w n u a)=output p (subst_term(replace_zero t)d)(subst_term(replace_zero t)w)(subst_term(replace_zero t)n)(subst_term(replace_zero t)u)(subst_term(replace_zero t)a).
Proof. unfold inst;rewrite output_sub;apply output_ext;intro i;apply instantiate_shift_term. Qed.
Definition align G p d w n u a D W N U A (eqd:derives G (Eq d D))(eqw:derives G (Eq w W))(eqn:derives G (Eq n N))(equ:derives G (Eq u U))(eqa:derives G (Eq a A))(O:derives G (output p d w n u a)):derives G (output p D W N U A).
Proof.
 pose proof (eq_subst G d D (output (ren S p)(Var 0)(shift_term w)(shift_term n)(shift_term u)(shift_term a)) eqd) as dd.
 pose proof (eq_subst G w W (output (ren S p)(shift_term D)(Var 0)(shift_term n)(shift_term u)(shift_term a)) eqw) as ww.
 pose proof (eq_subst G n N (output (ren S p)(shift_term D)(shift_term W)(Var 0)(shift_term u)(shift_term a)) eqn) as nn.
 pose proof (eq_subst G u U (output (ren S p)(shift_term D)(shift_term W)(shift_term N)(Var 0)(shift_term a)) equ) as uu.
 pose proof (eq_subst G a A (output (ren S p)(shift_term D)(shift_term W)(shift_term N)(shift_term U)(Var 0)) eqa) as aa.
 rewrite !inst_output in dd,ww,nn,uu,aa;cbn [subst_term replace_zero] in dd,ww,nn,uu,aa;rewrite !instantiate_shift_term in dd,ww,nn,uu,aa;exact (aa (uu (nn (ww (dd O))))).
Defined.
Definition fields (p:fs) d w n u a:=[width(p 12);d;w;p 14;raw0 p;old p;n;u;a].
Definition agrees G p d w n u a k s:=forall i,derives G (Eq (nth i (coords k s) Zero)(nth i (fields p d w n u a) Zero)).
Definition first G p d w n u a s (M:derives G (seed p))(E:agrees G p d w n u a Start s):derives G (output p d w n u a).
Proof.
 eapply align;[exact (E 1)|exact (E 2)|eapply transitivity;[apply symmetry;exact (E 3)|exact (E 6)]|eapply transitivity;[apply symmetry;exact (E 4)|exact (E 7)]|eapply transitivity;[apply symmetry;exact (E 5)|exact (E 8)]|exact (ArithmeticRetainedRouteOperations.start G p M)].
Defined.
Definition action G p d w n u a (copy:bool) s (M:derives G (seed p))(H:derives G (Le d (p 13)))(I:derives G (prior p d))
 (E:agrees G p d w n u a (if copy then Copy else Sweep) s)(O:derives G (data p (if copy then Copy else Sweep) s)):derives G (output p d w n u a).
Proof.
 assert (le:derives G (Le (Succ(s 1)) d)) by (eapply right_equality;[destruct copy;exact (E 1)|apply reflexive]).
 pose proof (transitive _ _ _ _ le H) as horizon;pose proof (ArithmeticCallBounds.forget_successor _ _ _ horizon) as before.
 assert (past:derives G (head p (s 1)(s 2)(if copy then Succ(s 6) else s 6)(s 7)(s 8))).
 { destruct copy;eapply ArithmeticFactTransport.transport;[|eapply and_left;exact O| |eapply and_left;exact O];repeat first [split|exact tt|apply eq_reflexivity|exact (E 0)|exact (E 3)|exact (E 4)|exact (E 5)]. }
 pose proof (child _ _ _ _ _ _ _ _ I le before past) as ih;destruct copy.
 - eapply align;[exact (E 1)| |exact (E 6)|exact (E 7)|exact (E 8)|eapply ArithmeticRetainedRouteOperations.copied;[exact M|exact horizon|exact ih|eapply and_right;exact O]].
   eapply transitivity;[|exact (E 2)];unfold ab,ArithmeticTableAppend.append;apply addition;[apply eq_reflexivity|apply multiplication;[apply exponential,multiplication;[apply symmetry;exact (E 0)|apply eq_reflexivity]|apply eq_reflexivity]].
 - eapply align;[exact (E 1)|exact (E 2)|exact (E 6)|exact (E 7)|exact (E 8)|eapply ArithmeticRetainedRouteOperations.swept;[exact M|exact horizon|exact ih|eapply and_right;exact O]].
Defined.
Definition step G p d w n u a (M:derives G (seed p))(H:derives G (Le d (p 13)))(I:derives G (prior p d))(O:derives G (head p d w n u a)):derives G (output p d w n u a).
Proof.
 eapply (ArithmeticOccurrenceRouteInversion.invert G p (width(p 12)) d w (p 14)(raw0 p)(old p) n u a);[pose proof (and_left _ _ _ M) as c;get c|exact O|].
 intros J g m k s E V;rewrite output_ren;pose proof (m _ M) as mm;rewrite ArithmeticRetainedRouteOperations.seed_ren in mm;pose proof (m _ I) as ii;rewrite prior_ren in ii.
 assert (e:agrees J (ren g p)(rn g d)(rn g w)(rn g n)(rn g u)(rn g a) k s).
 { intro i;pose proof (E i) as en;destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];cbn [nth] in en;try exact en.
   all: first [rewrite ArithmeticOccurrenceRouteLive.width_ren in en;exact en|unfold raw0 in en;rewrite binary_rename in en;exact en|unfold old,ArithmeticRankedRedexProgram.binder_stamp in en;rewrite !ArithmeticCallSyntax.pair_rename in en;exact en|destruct i;exact en]. }
 destruct k;[eapply first;[exact mm|exact e]|eapply (action _ _ _ _ _ _ _ false);[exact mm|exact (m _ H)|exact ii|exact e|exact V]|eapply (action _ _ _ _ _ _ _ true);[exact mm|exact (m _ H)|exact ii|exact e|exact V]].
Defined.
Definition at_row G p d (M:derives G (seed p))(I:derives G (prior p d)):derives G (row p d).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 pose proof (push 4 (p 0) G _ M) as mm;unfold raise in mm;rewrite ArithmeticRetainedRouteOperations.seed_ren in mm;pose proof (push 4 (p 0) G _ I) as ii;unfold raise in ii;rewrite prior_ren in ii.
 eapply step;[do 2 apply under;exact mm|apply under,here|do 2 apply under;exact ii|apply here].
Defined.
Theorem project G p d w n u a (M:derives G (seed p))(H:derives G (Le d (p 13)))(O:derives G (head p d w n u a)):derives G (output p d w n u a).
Proof.
 assert (whole:derives G (All (property p))).
 { apply ArithmeticStrongInduction.course_of_values;[apply row_bounded|];apply all_intro,imp_intro.
   eapply at_row;[pose proof (renaming _ _ S M) as m;rewrite ArithmeticRetainedRouteOperations.seed_ren in m;apply under;exact m|unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite property_ren;apply here]. }
 pose proof (all_elim G _ d whole) as r;rewrite property_inst in r;exact (use G p d w n u a r H O).
Qed.
End ArithmeticRetainedRouteDescent.
Print Assumptions ArithmeticRetainedRouteDescent.project.
