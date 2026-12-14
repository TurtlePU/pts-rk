(** Arbitrary repeated weakening at any cutoff below the substitution
    place. Each induction step reuses the same compact checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDomainDeductions ArithmeticSourceModelWitnesses
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionWitnesses ArithmeticFusedSymbolicLowerOffsetSyntax
 ArithmeticFusedSymbolicLowerOffsetStep ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticDiscreteOrder ArithmeticCallBounds.
Module ArithmeticFusedSymbolicLowerOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax ArithmeticFusedSymbolicLowerOffsetSyntax.ArithmeticFusedSymbolicLowerOffsetSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=ArithmeticOffsetSubstitutionWitnesses.one. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition choose G P k d a X (o:derives G(one P k d a))
 (go:forall J f b,mv G J f->derives J(offset (rename_parameters f P)(rn f k)(rn f d)(rn f a)b)->derives J(rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact o|]. unfold shift_formula;eapply (go _ S (Var 0) (ArithmeticSourceModelWitnesses.under_binder _ _));eapply and_right;apply here. Defined.
Local Ltac carry m h:=let z:=fresh in pose proof (m _ h) as z;
  first [rewrite conditions_rename in z|rewrite ArithmeticOffsetSubstitutionWitnesses.one_rename in z|rewrite range_rename in z|
  rewrite offset_rename in z|rewrite fact_rename in z|idtac];cbn [rename_formula map rename_term] in z;clear h;rename z into h.
Definition successor_point G P n j k u t s d v1 h1 x1 (mm:derives G(conditions P))(kj:derives G(Le k j))(jn:derives G(Le j n))
 (sd:derives G(Le(Succ d)(source_bound P)))(su:derives G(fact(source_table P)(Succ(source_bound P))Scope[n;u]))
 (st:derives G(fact(source_table P)(Succ(source_bound P))Scope[Succ n;t]))(ss:derives G(fact(source_table P)(Succ(source_bound P))Scope[n;s]))
 (prev:derives G(range P j k u t s d))(cv:derives G(offset P k(Succ d)u v1))(ch:derives G(offset P k(Succ d)t h1))(cx:derives G(offset P k(Succ d)s x1)):
 derives G(output P (Add j(Succ d))v1 h1 x1).
Proof.
 pose proof (ArithmeticCallBounds.forget_successor G d _ sd) as fit.
 pose (kn:=transitive G k j n kj jn).
 pose proof (ArithmeticOffsetSubstitutionWitnesses.construct_one G P n k d u mm fit kn su) as eu.
 pose proof (ArithmeticOffsetSubstitutionWitnesses.construct_one G P (Succ n) k d t mm fit (successor_right G k n kn)st) as et.
 pose proof (ArithmeticOffsetSubstitutionWitnesses.construct_one G P n k d s mm fit kn ss) as es.
 clear kn ss sd. eapply choose;[exact eu|];intros J f v m hv;rewrite output_rename.
 carry m et;carry m es;carry m mm;carry m kj;carry m jn;carry m fit;carry m su;carry m st;carry m prev;carry m cv;carry m ch;carry m cx.
 eapply choose;[exact et|];intros L g h m1 hh;rewrite output_rename.
 carry m1 es;carry m1 mm;carry m1 kj;carry m1 jn;carry m1 fit;carry m1 su;carry m1 st;carry m1 prev;carry m1 cv;carry m1 ch;carry m1 cx;carry m1 hv.
 eapply choose;[exact es|];intros F l x m2 hx;rewrite output_rename.
 carry m2 mm;carry m2 kj;carry m2 jn;carry m2 fit;carry m2 su;carry m2 st;carry m2 prev;carry m2 cv;carry m2 ch;carry m2 cx;carry m2 hv;carry m2 hh.
 eapply ArithmeticFusedSymbolicLowerOffsetStep.advance;[exact mm|exact fit|exact kj|exact jn|exact su|exact st| |exact hv|exact hh|exact hx|exact cv|exact ch|exact cx].
 eapply use_range;[exact prev|exact hv|exact hh|exact hx].
Qed.
Definition zero_range G P j k u t s
 (HM:derives G (conditions P))
 (HO:derives G (fact (source_table P) (Succ (source_bound P)) Substitute [j;u;t;s])) : derives G (range P j k u t s Zero).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 (offset_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 (offset_bound P) G _ HO) as PHO;unfold ArithmeticQuantifierBlocks.raise in PHO;rewrite fact_rename in PHO;cbn [map rename_term] in PHO.

 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce;repeat apply imp_intro.
 eapply ArithmeticFusedSymbolicLowerOffsetStep.zero_value;[relax PHM|relax PHO|apply under,under,here|apply under,here|apply here]. Defined.
Definition successor_range G P n j k u t s d
 (HM:derives G (conditions P))
 (HJ:derives G (Le k j))
 (HK:derives G (Le j n))
 (HD:derives G (Le (Succ d) (source_bound P)))
 (SU:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;u]))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;s]))
 (HP:derives G (range P j k u t s d)) : derives G (range P j k u t s (Succ d)).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 (offset_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 (offset_bound P) G _ HJ) as PHJ;unfold ArithmeticQuantifierBlocks.raise in PHJ;cbn [map rename_term] in PHJ.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 (offset_bound P) G _ HK) as PHK;unfold ArithmeticQuantifierBlocks.raise in PHK;cbn [map rename_term] in PHK.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 (offset_bound P) G _ HD) as PHD;unfold ArithmeticQuantifierBlocks.raise in PHD;cbn [map rename_term] in PHD.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 (offset_bound P) G _ SU) as PSU;unfold ArithmeticQuantifierBlocks.raise in PSU;rewrite fact_rename in PSU;cbn [map rename_term] in PSU.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 (offset_bound P) G _ ST) as PST;unfold ArithmeticQuantifierBlocks.raise in PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 (offset_bound P) G _ SS) as PSS;unfold ArithmeticQuantifierBlocks.raise in PSS;rewrite fact_rename in PSS;cbn [map rename_term] in PSS.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 (offset_bound P) G _ HP) as PHP;unfold ArithmeticQuantifierBlocks.raise in PHP;rewrite range_rename in PHP;cbn [map rename_term] in PHP.

 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce;repeat apply imp_intro.
 eapply successor_point;
 [relax PHM|relax PHJ|relax PHK|relax PHD|relax PSU|relax PST|relax PSS|relax PHP|apply under,under,here|apply under,here|apply here]. Defined.

Definition all_offsets G P n j k u t s
 (HM:derives G (conditions P))
 (HJ:derives G (Le k j))
 (HK:derives G (Le j n))
 (SU:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;u]))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;s]))
 (HO:derives G (fact (source_table P) (Succ (source_bound P)) Substitute [j;u;t;s])) : derives G (All (property P j k u t s)).
Proof.

 apply induct;[apply at_bounded|rewrite property_inst;apply imp_intro;eapply zero_range;[relax HM|relax HO]|].
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HJ) as PHJ;cbn [map rename_term] in PHJ.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [map rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S SU) as PSU;rewrite fact_rename in PSU;cbn [map rename_term] in PSU.
 pose proof (renaming _ _ Datatypes.S ST) as PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (renaming _ _ Datatypes.S SS) as PSS;rewrite fact_rename in PSS;cbn [map rename_term] in PSS.

 apply all_intro,imp_intro;rewrite property_next;apply imp_intro.
 eapply successor_range;[relax PHM|relax PHJ|relax PHK|apply here|relax PSU|relax PST|relax PSS|].
 eapply imp_elim;[apply under,here|apply ArithmeticCallBounds.forget_successor,here]. Defined.
Definition substitute_transport G P n j k u t s d v h x
 (HM:derives G (conditions P))
 (HJ:derives G (Le k j))
 (HK:derives G (Le j n))
 (SU:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;u]))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;s]))
 (HO:derives G (fact (source_table P) (Succ (source_bound P)) Substitute [j;u;t;s]))
 (HD:derives G (Le d (source_bound P)))
 (HV:derives G (offset P k d u v))
 (HH:derives G (offset P k d t h))
 (HT:derives G (offset P k d s x)) : derives G (output P (Add j d) v h x).
Proof.

 pose proof (all_elim G _ d (all_offsets G P n j k u t s HM HJ HK SU ST SS HO)) as H;rewrite property_inst in H.
 exact (use_range G P j k u t s d v h x (imp_elim _ _ _ H HD) HV HH HT). Defined.

End ArithmeticFusedSymbolicLowerOffset.
Print Assumptions ArithmeticFusedSymbolicLowerOffset.substitute_transport.
