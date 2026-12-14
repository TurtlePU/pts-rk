(** Measures on the two actual outputs of the marked pass. Each side uses
    its own input mass. The sort ceiling is common to both sides. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesPositive ArithmeticBoundedTermNodes ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortViews
 ArithmeticWorkerBodySortShift ArithmeticWorkerBodyRankOneCounts ArithmeticParallelSortSubstitution
 ArithmeticParallelBetaCounts ArithmeticShiftNodesSyntax ArithmeticSubstitutionNodesSyntax ArithmeticAdditionOrder
 ArithmeticCallSyntax ArithmeticExponentLaws ArithmeticSourceModelWitnesses ArithmeticDigitBounds.
From ManuscriptPassSize Require PassMass.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition env:=nat->term.
Definition map_env (f:nat->nat)(p:env) i:=rename_term f(p i).
Local Abbreviation rn:=rename_term.
Local Abbreviation nodes:=ArithmeticTermNodesProgram.fact.
Local Abbreviation entry:=ArithmeticBoundedTermNodes.entry.
Local Abbreviation sorts:=ArithmeticWorkerBodySortSupport.fact.
Local Abbreviation qn:=ArithmeticTermNodesProgram.query.
Local Abbreviation qs:=ArithmeticWorkerBodySortSupport.query.
(** Pass width and table; original width and table; mass width and table;
    sort width and table; sort threshold. *)
Definition models (p:env):=And(table(p 0)(p 2)(p 3)(p 1))
 (And(old(p 2)(p 3))(And(ArithmeticTermNodesProgram.model(p 4)(p 5))
 (And(ArithmeticWorkerBodySortSupport.model(p 6)(p 7))
 (And(Le(qn(p 0)(Exp(p 0)))(p 4))
 (And(Le(qn(p 2)(Exp(p 0)))(p 4))
 (And(Le(qs(p 8)(p 0))(p 6))(Le(qs(p 8)(p 2))(p 6)))))))).
Definition initial (p:env) t i:=And(nodes(p 4)(p 5)t i)(sorts(p 6)(p 7)(p 8)t).
Definition result (p:env) t i:=And(entry(p 4)(p 5)(Exp i)t)(sorts(p 6)(p 7)(p 8)t).
Lemma models_ren p f:rename_formula f(models p)=models(map_env f p).
Proof. unfold models,old,qn,qs,map_env;cbn [rename_formula rename_term];
 rewrite table_ren,model_rename,ArithmeticTermNodesProgram.model_rename,ArithmeticWorkerBodySortSupport.model_rename,!ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma initial_ren p t i f:rename_formula f(initial p t i)=initial(map_env f p)(rn f t)(rn f i).
Proof. unfold initial,map_env;cbn [rename_formula];rewrite ArithmeticTermNodesProgram.fact_rename,ArithmeticWorkerBodySortSupport.fact_rename;reflexivity. Qed.
Lemma result_ren p t i f:rename_formula f(result p t i)=result(map_env f p)(rn f t)(rn f i).
Proof. unfold result,map_env;cbn [rename_formula];rewrite ArithmeticBoundedTermNodes.entry_rename,ArithmeticWorkerBodySortSupport.fact_rename;reflexivity. Qed.
Ltac part h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in part r].
Lemma retained G p t i (I:derives G(initial p t i)):derives G(result p t i).
Proof. apply and_intro;[apply PassMass.retain|];part I. Qed.
Lemma node G p q a b i j (M:derives G(models p))(J:derives G(Le(Succ Zero)j))
 (cost:derives G(Le(PassMass.parent i j)(p 0)))(code:derives G(Le(binary(ArithmeticBinaryConstructors.tag q)a b)(p 0)))
 (A:derives G(result p a i))(B:derives G(result p b j)):
 derives G(result p (binary(ArithmeticBinaryConstructors.tag q)a b)(PassMass.parent i j)).
Proof.
 apply and_intro.
 - eapply (ArithmeticParallelBetaCounts.open_count _ _ _ _ _ _ (and_left _ _ _ A));intros K f l mv L F.
   pose proof(mv _ B)as right;rewrite result_ren in right.
   eapply (ArithmeticParallelBetaCounts.open_count _ _ _ _ _ _ (and_left _ _ _ right));intros K' g r mv' R Z.
   unfold shift_term;rewrite !ArithmeticBoundedTermNodes.entry_rename,!ArithmeticBinaryConstructors.binary_rename.
   pose proof(mv' _ (mv _ M))as models';rewrite !models_ren in models'.
   pose proof(mv' _ F)as first;rewrite ArithmeticTermNodesProgram.fact_rename in first.
   pose proof(mv' _ (mv _ code))as bound;cbn [rename_formula] in bound;rewrite !ArithmeticBinaryConstructors.binary_rename in bound.
   eapply PassMass.node;[part models'|exact(mv' _ (mv _ J))|exact(mv' _ L)|exact R|exact first|exact Z|].
   eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[exact bound|apply ArithmeticExponentLaws.monotone;exact(mv' _ (mv _ cost))]|part models'].
 - eapply ArithmeticWorkerBodySortSupport.node;[part M|part A|part B|].
   eapply transitive;[apply ArithmeticWorkerBodySortShift.query_monotone;[exact code|apply reflexive]|part M].
Qed.
Lemma fire G p ann b a out i j (M:derives G(models p))(cost:derives G(Le(PassMass.parent i j)(p 0)))
 (F:derives G(result p(binary TLam ann b)i))(A:derives G(result p a j))
 (cut:derives G(fact(p 3)(Succ(p 2))Substitute[Zero;a;b;out])):
 derives G(result p out(PassMass.parent i j)).
Proof.
 pose proof(PassMass.joined G i j (Exp i)(Exp j)(reflexive _ _)(reflexive _ _))as prod.
 assert(C:derives G(Le(Mul(Exp i)(Exp j))(Exp(PassMass.parent i j)))).
 { eapply transitive;[exact prod|apply ArithmeticExponentLaws.monotone,successor_right,reflexive]. }
 apply and_intro.
 - eapply ArithmeticBoundedTermNodes.enlarge;[exact C|].
   eapply (ArithmeticParallelBetaCounts.substitute _ (p 2)(p 3) _ _ a b out _ _ (Exp(p 0)));
   [part M|part M|part M|exact cut|eapply transitive;[exact C|apply ArithmeticExponentLaws.monotone,cost]|
    eapply ArithmeticWorkerBodyRankOneCounts.body_count;[part M|part F]|part A].
 - eapply (ArithmeticParallelSortSubstitution.preserve _ (p 2)(p 3) _ _ _ b Zero a out);
   [part M|part M|part M| |part A|exact cut].
   eapply and_right;exact(ArithmeticWorkerBodySortViews.children _ ArithmeticBinaryConstructors.LamNode _ _ _ ann b
     ltac:(part M) (and_right _ _ _ F)).
Qed.
Print Assumptions node.
Print Assumptions fire.
