From Stdlib Require Import List Lia.
From SourceInduction Require Import PacketRows.
From ManuscriptFormationOperator Require Side Reserve.
From ManuscriptFormationPairs Require Conversion.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticSourceJudgmentFields ArithmeticUniversalBlocks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition sides z c d D l r A:=And(Side.saved z(tj d D l A)c)(Side.saved z(tj d D r A)c).
Definition branch z c j (a:nat->term):=Imp(Eq j(ej(a 0)(a 1)(a 2)(a 3)(a 4)))(sides z c(a 0)(a 1)(a 2)(a 3)(a 4)).
Definition property z c j:=ArithmeticBoundedQuantifierBlocks.alls 5 z(branch(up 5 z)(up 5 c)(up 5 j)Var).
Definition extra:=property(Var 2)(Var 1)(Var 0).
Definition joint:=Trace.template extra.
Lemma small:bounded extra.
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[constructor|apply bounded_and;apply Side.small]. Qed.
Lemma ej_sub a b c d e f:subst_term f(ej a b c d e)=ej(subst_term f a)(subst_term f b)(subst_term f c)(subst_term f d)(subst_term f e).
Proof. unfold ej,unary;repeat rewrite ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma branch_sub z c j a f:subst_formula f(branch z c j a)=branch(subst_term f z)(subst_term f c)(subst_term f j)(fun i=>subst_term f(a i)).
Proof. unfold branch,sides;cbn [subst_formula];rewrite ej_sub,!Side.applied,!ProductRows.tj_sub;reflexivity. Qed.
Lemma applied z c j f:subst_formula f(property z c j)=property(subst_term f z)(subst_term f c)(subst_term f j).
Proof. unfold property;rewrite ArithmeticUniversalBlocks.block_subst,branch_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma components z c j:packet joint z c j=And(Trace.property z c j)(property z c j).
Proof. unfold packet,joint,Trace.template,extra;cbn [subst_formula];rewrite Trace.applied,applied;reflexivity. Qed.
Lemma wire G z c j k (eq:derives G(Eq j k))(left:derives G(Side.saved z j c)):derives G(Side.saved z k c).
Proof. pose proof(eq_subst G j k(Side.saved(shift_term z)(Var 0)(shift_term c)))as step.
 unfold inst in step;rewrite !Side.applied,!instantiate_shift_term in step;exact(step eq left). Qed.
Theorem equality G z c d D l r A (left:derives G(Side.saved z(tj d D l A)c))(right:derives G(Side.saved z(tj d D r A)c)):
 derives G(packet joint z c(ej d D l r A)).
Proof.
 rewrite components;apply and_intro.
 - apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
   eapply (ArithmeticTreeDeductions.unary_distinct _ ERefl CVar);[discriminate|apply here].
 - apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
   match goal with |-derives (?F::?C) _ =>pose(m:=ArithmeticSourceModelWitnesses.under_block 5 G z F);
    pose proof(here C F)as E end.
   match type of E with derives ?K _ => change(derives K (Eq(ej(up 5 d)(up 5 D)(up 5 l)(up 5 r)(up 5 A))(ej(Var 0)(Var 1)(Var 2)(Var 3)(Var 4))))in E end.
   destruct (ArithmeticSourceJudgmentFields.ej_fields _ _ _ _ _ _ _ _ _ _ _ E)as [ed [eD [el [er eA]]]].
   apply and_intro;[pose proof(m _ left)as row|pose proof(m _ right)as row].
   all:rewrite Side.moved,ArithmeticTypedSourceTreeViews.tj_rename in row.
   all:eapply wire;[|exact row];apply ArithmeticTypedSourceApplicationRules.tj_equal;eassumption.
Qed.
Theorem read G z c d D l r A W R (width:le G W z)
 (row:derives G(fact R(Succ W)Tree[c;ej d D l r A]))(has:derives G(packet joint z c(ej d D l r A))):
 derives G(sides z c d D l r A).
Proof. rewrite components in has. pose(a:=fun i=>nth i[d;D;l;r;A]Zero).
 pose proof(Workspace.field _ _ _ _ _ 1 row)as label;cbn[nth]in label.
 assert(fit:forall i,i<5->le G(a i)z).
 { intros [|[|[|[|[|i]]]]] idx;try lia;unfold a;cbn[nth]. all:eapply transitive;[|exact width];unfold ej,unary in label;PacketRows.component label. }
 pose(all:=ArithmeticUniversalBlocks.assigned 5 G z _ a fit(and_right _ _ _ has)).
 rewrite branch_sub,!ArithmeticLocalAssignments.assign_up in all.
 exact(imp_elim _ _ _ all(eq_reflexivity _ _)).
Qed.
Theorem typing G z c d D t B g (side:derives G(Side.saved z(tj d D B(unary TSort g))c)):
 derives G(packet joint z c(tj d D t B)).
Proof.
 rewrite components;apply and_intro;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 - match goal with |-derives (?F::?C) _ =>pose(m:=ArithmeticSourceModelWitnesses.under_block 4 G z F);pose proof(here C F)as E end.
   match type of E with derives ?K _ => change(derives K (Eq(tj(up 4 d)(up 4 D)(up 4 t)(up 4 B))(tj(Var 0)(Var 1)(Var 2)(Var 3))))in E end.
   destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ E)as [ed [eD [et eB]]].
   eapply Side.classify;[apply reflexive|apply reflexive|].
   pose proof(m _ side)as row;rewrite Side.moved,ArithmeticTypedSourceTreeViews.tj_rename in row.
   eapply wire;[|exact row]. apply ArithmeticTypedSourceApplicationRules.tj_equal;[exact ed|exact eD|exact eB|apply eq_reflexivity].
 - apply false_elim. eapply(ArithmeticTreeDeductions.unary_distinct _ CVar ERefl);[discriminate|apply here].
Qed.
Theorem rule8 G V R q out c b d D t A (raw:derives G(model V R(Succ V)))
 (child:derives G(fact R(Succ V)Tree[b;tj d D t A]))(cap:le G b c)(fit:le G V q)
 (room:le G(ArithmeticTermTowerBounds.iterate 2442 q)out):derives G(packet joint out c(ej d D t t A)).
Proof. pose(side:=Conversion.save _ _ _ _ _ _ _ raw child cap(Conversion.funded _ _ _ _ fit room)).
 exact(equality _ _ _ _ _ _ _ _ side side). Qed.
Theorem rule7 G V R q out c b d D t A B g (fit:le G V q)(grow:le G q out)(cap:le G b c)
 (row:derives G(fact R(Succ V)Tree[b;ej d D A B(unary TSort g)]))
 (child:derives G(packet joint q b(ej d D A B(unary TSort g)))):
 derives G(packet joint out c(tj d D t B)).
Proof. pose(s:=read _ _ _ _ _ _ _ _ _ _ fit row child).
 apply (typing _ _ _ _ _ _ _ g). exact(Side.grow _ _ _ _ _ _ grow cap(and_right _ _ _ s)).
Qed.
Print Assumptions rule8.
Print Assumptions rule7.
