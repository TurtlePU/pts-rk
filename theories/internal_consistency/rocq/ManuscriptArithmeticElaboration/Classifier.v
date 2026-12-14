(** The original classifier, its physical formation proof, both tagged terms,
    the numerical grade, and the six-rule formation of that universe. *)
From ManuscriptArithmeticElaboration Require Export NumericFormation SourceGrade SourcePacket.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier.
From ManuscriptArithmeticDecoration Require Import TagPackets TagInductionRules.
From ManuscriptArithmeticTyping Require TypingViews TypingProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation sub:=subst_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation rr R Q op xs:=(fact R(Succ Q)op xs).
(** Slots 0..3 are the packet checker, its table, the tag table, and the
    original subject proof. Slots 4..7 name the original typing judgment.
    Slots 8..14 give the numerical checker, six-rule table and paired context. *)
Definition rows (e:nat->term) g p v:=
 And (SourcePacket.formation (e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)(e 7) g p)
 (And (rr (e 9)(e 8) Natural[g;v]) (NumericFormation.judgment(e 10)(e 11)(e 12)(e 13)(e 14)g)).
Definition result (e:nat->term):=ArithmeticBoundedQuantifierBlocks.exists_block 3 (e 8)
  (rows (fun i=>up 3(e i))(Var 2)(Var 1)(Var 0)).
Definition environment Q R H c d C t A W S V K n D E i :=
 nth i [Q;R;H;c;d;C;t;A;W;S;V;K;n;D;E] Zero.
Lemma tag_sub W R H c d D t A g p s:
 subst_formula s (SourcePacket.formation W R H c d D t A g p)=
 SourcePacket.formation(sub s W)(sub s R)(sub s H)(sub s c)(sub s d)(sub s D)(sub s t)(sub s A)(sub s g)(sub s p).
Proof. unfold SourcePacket.formation;cbn [subst_formula];rewrite !fact_subst,!TagPackets.packet_sub;reflexivity. Qed.
Lemma rows_sub e g p v s:subst_formula s(rows e g p v)=rows (fun i=>sub s(e i)) (sub s g)(sub s p)(sub s v).
Proof. unfold rows,NumericFormation.judgment;cbn [subst_formula];rewrite tag_sub;rewrite !fact_subst;reflexivity. Qed.
Lemma result_ren e f:rename_formula f(result e)=result(fun i=>rn f(e i)).
Proof.
 unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename. unfold rows,NumericFormation.judgment.
 cbn [rename_formula];rewrite SourcePacket.formation_ren,!fact_rename.
 cbn [map rn];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity.
Qed.
Lemma result_ext e a (same:forall i,e i=a i):result e=result a.
Proof. unfold result,rows;rewrite !same;reflexivity. Qed.
Lemma put G e g p v (gW:derives G(Le g(e 8)))(pW:derives G(Le p(e 8)))(vW:derives G(Le v(e 8)))
 (r:derives G(rows e g p v)):derives G(result e).
Proof. pose (a:=fun i=>nth i [v;p;g] Zero).
 eapply(ArithmeticWitnessAssignments.witnesses _ 3 _ _ a).
 - intros [|[|[|j]]] h;try lia;first [exact vW|exact pW|exact gW].
 - rewrite rows_sub. unfold rows in *;rewrite !ArithmeticLocalAssignments.assign_up;exact r.
Qed.
Lemma with_value G W S g Z (row:derives G(SourceGrade.value W S g))
 (use:forall J f,extends G J f->forall v,derives J(rr(rn f S)(rn f W) Natural [rn f g;v])->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ex_elim;[exact row|]. match goal with |-derives (?X::?L) _=>
  apply(use _ _ (under_binder G X)(Var 0));exact(and_right _ _ _ (here L X)) end. Qed.
Theorem from_packet G e q (saved:derives G(OriginalPackets.completed q (e 3)(tj(e 4)(e 5)(e 6)(e 7))))
 (cap:derives G(Le q(e 0)))(src:derives G(model(e 0)(e 1)(Succ(e 0))))
 (tagger:derives G(SubjectTags.model(Storage.ceiling(e 0))(e 2)))
 (dest:derives G(model(e 8)(e 9)(Succ(e 8))))(room:derives G(Le(ArithmeticScopeCarrier.scope_limit(e 0))(e 8)))
 (six:derives G(TypingProgram.model(e 10)(e 9)(Succ(e 8))(e 11)))
 (ctx:derives G(NumericFormation.telescope(e 10)(e 11)(e 12)(e 13)(e 14)))
 (nW:derives G(Le(e 12)(e 8)))(dW:derives G(Le(e 13)(e 8)))(eW:derives G(Le(e 14)(e 8)))
 (paid:derives G(Le(NumericFormation.width TypingProgram.ax_sort(e 8))(e 10))):
 derives G(result e).
Proof.
 eapply(SourcePacket.parse _ _ _ _ _ _ _ _ _ _ _ saved cap src tagger).
 intros J f mf g p P. rewrite result_ren. moved mf src sm. moved mf dest dm.
 pose proof(mf _ room) as fit;change (derives J(Le(rn f(ArithmeticScopeCarrier.scope_limit(e 0)))(rn f(e 8)))) in fit.
 rewrite ArithmeticScopeCarrier.scope_limit_rename in fit.
 pose (tree:=and_left _ _ _ (and_right _ _ _ P)).
 eapply (with_value _ _ _ _ _ (SourceGrade.from_formation _ _ _ _ _ p _ _ _ g sm dm fit tree)).
 intros L h mh v grade. rewrite result_ren.
 pose proof(mh _ P) as P';rewrite SourcePacket.formation_ren in P'.
 pose (tree':=and_left _ _ _ (and_right _ _ _ P')).
 pose (gB:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 grade)).
 pose (vB:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 grade)).
 eapply put;[exact gB| |exact vB|].
 - eapply transitive;[exact (OriginalPackets.within _ _ _ _ _ 0 tree')|exact (mh _ (ArithmeticScopeCarrier.carrier_bound _ _ _ fit))].
 - apply and_intro;[exact P'|apply and_intro;[exact grade|]].
   eapply NumericFormation.sort_row;[| |exact grade|exact(mh _ (mf _ nW))|exact(mh _ (mf _ dW))|exact(mh _ (mf _ eW))|exact gB|exact vB|].
   + pose proof(mf _ six)as k;rewrite TypingViews.model_ren in k;pose proof(mh _ k)as k';rewrite TypingViews.model_ren in k';exact k'.
   + unfold NumericFormation.telescope in ctx; moved mf ctx ct;moved mh ct ct';exact ct'.
   + pose proof(mf _ paid)as b;cbn[rename_formula] in b;rewrite NumericFormation.width_ren in b.
     pose proof(mh _ b)as b';cbn [rename_formula] in b';rewrite NumericFormation.width_ren in b';exact b'.
Qed.
Print Assumptions from_packet.
