(** The antecedent on each slot is discharged by the original root width.
    Only the two positions of the literal Children list enter Walk.child. *)
From Stdlib Require Import List Lia.
From ManuscriptSignedAnchor Require Entry Walk.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptAnnotatedHandlers Require Visits Slot.
From ManuscriptAnchoredApplication Require Pair.
From ManuscriptSignedApplication Require Endpoint Node Site.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptWholePair Require Children.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From ManuscriptTaggedProduct Require Principal.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticSourcePremiseInduction ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCallCongruence.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation k:=RuleGraph.application_eq.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation pos e c:=(Entry.position(t e)c).
Lemma child_position G e c j key ps i (idx:i<length ps)(parent:derives G(pos e c))
 (shape:derives G(Eq(pair_term j(pair_term key(codes ps)))c)):
 derives G(Imp(Le c(t e 20))(pos e(nth i ps Zero))).
Proof.
 apply imp_intro. pose(T:=Le c(t e 20)). pose(J:=T::G).
 pose(cast:=eq_subst J c(pair_term j(pair_term key(codes ps)))
  (And(PhysicalOccurrence.occurs(shift_term(t e 20))(shift_term(t e 8))(Var 0))(Le(Var 0)(shift_term(t e 20))))
  (ArithmeticEquality.symmetry _ _ _ (under _ T _ shape))).
 unfold inst in cast;cbn [subst_formula]in cast;rewrite !PhysicalOccurrence.occurs_sub,!ArithmeticEquality.instantiate_shift_term in cast.
 pose(root:=cast(and_intro _ _ _ (under _ T _ parent)(here G T))).
 exact(Children.member _ _ _ _ _ idx(Children.right _ _ _ _ _(Children.right _ _ _ _ _(and_left _ _ _ root,and_right _ _ _ root)))).
Qed.
Lemma history_ren e c f:rename_formula f(Walk.history e c)=Walk.history(act f e)(rn f c).
Proof. unfold Walk.history;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticSourcePremiseInduction.property_rename;reflexivity. Qed.
Lemma cap G e c (w:Fold.world G e)(h:derives G(Le c(t e 8))):derives G(Le c(t e 20)).
Proof. pose(frame:=and_left _ _ _(Agreement.entry _ _ _(Fold.trace _ _ w))).
 exact(transitive _ _ _ _ h(Payment.within _ _ _ _ _ 0(and_left _ _ _(and_left _ _ _(and_right _ _ _ frame))))).
Qed.
Theorem rule:Walk.branch RuleGraph.application_eq.
Proof.
 intros G e c a cs world past position root kids guards tests.
 change(derives G(Query.task e c(ManuscriptSignedApplication.Endpoint.label a))).
 pose(js:=[ej(a 0)(a 1)(a 6)(a 7)(pi(a 4)(a 5));ej(a 0)(a 1)(a 8)(a 9)(a 4)]).
 eapply(TagInductionChildren.open_list 2 G(e 0)(e 1)cs js _ eq_refl(Fold.old _ _ world)kids).
 intros J f m ps len same rows;rewrite Slot.task_ren,ManuscriptSignedApplication.Endpoint.label_ren.
 pose proof(m _ root)as shape;cbn [rename_formula]in shape;rewrite !ArithmeticCallSyntax.pair_rename in shape.
 assert(full:derives J(Eq(pair_term(rn f(RuleGraph.label k a))(pair_term(rn f(RuleGraph.key k a))(codes ps)))(rn f c))).
 { eapply ArithmeticEquality.transitivity;[|exact shape];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact same]. }
 pose proof(rows 0 ltac:(lia))as l;pose proof(rows 1 ltac:(lia))as r;cbn [js nth]in l,r.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticBinaryConstructors.binary_rename in l.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in r.
 pose(two:=Node.Ports J(act f e)(rn f c)(act f a)(nth 0 ps Zero)(nth 1 ps Zero)l r
  (Principal.strict _ _ _ _ _ 0 full)(Principal.strict _ _ _ _ _ 1 full)).
 pose(w:=Fold.move _ _ _ _ m world). pose proof(m _ past)as hist;rewrite history_ren in hist.
 pose proof(m _ position)as loc;unfold Entry.position in loc;rewrite PhysicalOccurrence.occurs_ren in loc.
 pose(left:=child_position J(act f e)_ _ _ ps 0 ltac:(lia)loc full).
 pose(right:=child_position J(act f e)_ _ _ ps 1 ltac:(lia)loc full).
 apply Query.put;intros I g u v fit asked;rewrite ManuscriptSignedApplication.Endpoint.label_ren in asked.
 pose proof(u _ hist)as prior;rewrite history_ren in prior.
 pose(w1:=Fold.move _ _ _ _ u w).
 pose(size:=cap I(act g(act f e))_ w1(and_left _ _ _(and_right _ _ _(and_right _ _ _ asked)))).
 pose proof(u _ left)as lpos;pose proof(u _ right)as rpos;unfold Entry.position in lpos,rpos;
 cbn [rename_formula]in lpos,rpos;rewrite PhysicalOccurrence.occurs_ren in lpos,rpos.
 destruct(Node.move _ _ _ _ _ _ _ _ u two)as [fn arg fl al].
 eapply(Pair.at_query I(act g(act f e))_ (act g(act f a))_ _ v w1);[|exact asked].
 constructor;[refine(Visits.Leg _ _ _ _ _ _ _ _ _ fl fn _)|refine(Visits.Leg _ _ _ _ _ _ _ _ _ al arg _)].
 - exact(Walk.child _ _ _ _ _ prior fl fn(imp_elim _ _ _ lpos size)).
 - exact(Walk.child _ _ _ _ _ prior al arg(imp_elim _ _ _ rpos size)).
Qed.
Check rule : Walk.branch RuleGraph.application_eq.
Print Assumptions rule.
