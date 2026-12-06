(** Exhaustive, bounded inspection of already processed heads. Only three
    levels of the mark are needed to recognize App (Sort a) (Sort b). *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticCallArguments ArithmeticFormulaActions ArithmeticArgumentPruning.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews ScopedInputs Workspace Packets Layers LinkLeaves GradeDispatch.
From ManuscriptArithmeticDecoration Require SubjectTags.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Record cell G B := bounded_cell { word:term; within:derives G(Le word B) }.
Arguments bounded_cell {G B}. Arguments word {G B}. Arguments within {G B}.
Definition rooted {i G B T n} (t:tree i)(c:certified i G B T n t):cell G B :=
 bounded_cell _ (field _ _ _ _ _ 1 (scope_of _ _ _ _ _ _ c)).
Definition fst_cell {i G B T n} (t:tree (S i))(c:certified (S i) G B T n t):cell G B :=
 bounded_cell _ (first_limit _ _ _ _ _ _ c).
Definition snd_cell {i G B T n} (t:tree (S i))(c:certified (S i) G B T n t):cell G B :=
 bounded_cell _ (second_limit _ _ _ _ _ _ c).
Definition scope_cell {G B T n s}(c:derives G(sc B T n s)):cell G B:=bounded_cell _ (field _ _ _ _ _ 1 c).
Lemma all_cells G B (xs:list(cell G B)):limits G B (map word xs).
Proof. induction xs;[exact tt|exact (within a,IHxs)]. Qed.
Definition allowed k:Prop:=match k with rigid q|unmarked q=>q<>lambda | bad_tag q=>q<>app
 |bad_left q|bad_right q=>q<>universe|_=>False end.
Lemma enabled k (A:allowed k):valid k.
Proof. destruct k;try contradiction;destruct q;try (exfalso;apply A;reflexivity);
 vm_compute;repeat first [left;reflexivity|right]. Qed.
Definition inert_row G p n d s h u v k (xs:list(cell G (p 4))) (D:layer G p)
 (A:allowed k)(E:project (regs (map word xs)) k = stay d s h u v)
 (S0:derives G(sc (p 4)(p 5)n s))(H0:derives G(sc (p 4)(p 5)n h))
 (U0:derives G(sc (p 4)(p 5)n u))(V0:derives G(sc (p 4)(p 5)n v)):
 derives G(link_packet p n d s h u v).
Proof.
 eapply (keep _ _ _ _ _ _ _ _ k _ D);[destruct k;try contradiction;reflexivity|apply enabled,A|exact E|
 exact(big_regs _ _ _ D (all_cells _ _ xs))| | | |exact S0|exact H0|exact U0|exact V0].
 all:destruct k;try contradiction;apply eq_reflexivity.
Qed.


Lemma classified G p n (d:cell G (p 4)) (s:tree 1)(h:tree 3) u v (D:layer G p)
 (cs:certified 1 G (p 4)(p 5)n s)(ch:certified 3 G (p 4)(p 5)n h)
 (cu:derives G(sc (p 4)(p 5)n u))(cv:derives G(sc (p 4)(p 5)n v)):
 derives G(link_packet p n (word d) (value 1 s)(value 3 h)u v).
Proof.
 pose (m:=rooted h ch);pose (U:=scope_cell cu);pose (V:=scope_cell cv).
 pose (a:=fst_cell s cs);pose (b:=snd_cell s cs);pose (e:=fst_cell h ch);pose (g:=snd_cell h ch).
 pose (cs0:=scope_of _ _ _ _ _ _ cs);pose (ch0:=scope_of _ _ _ _ _ _ ch).
 assert (rig:shape_of 0 s<>lambda->derives G(link_packet p n (word d)(value 1 s)(value 3 h)u v)).
 { intro ne;eapply (inert_row _ _ _ _ _ _ _ _ (rigid (shape_of 0 s)) [d;a;b;m;U;V] D);
   [exact ne|idtac|exact cs0|exact ch0|exact cu|exact cv].
   unfold a,b,m,U,V,fst_cell,snd_cell,rooted,scope_cell;cbn [project map regs nth word];rewrite physical;reflexivity. }
 destruct s as [var code num|mode A body];[destruct var;apply rig;discriminate|destruct mode;try (apply rig;discriminate)]. clear rig.
 assert (unmark:shape_of 2 h<>lambda->derives G(link_packet p n (word d)(binary TLam A body)(value 3 h)u v)).
 { intro ne;eapply (inert_row _ _ _ _ _ _ _ _ (unmarked (shape_of 2 h)) [d;a;b;e;g;U;V] D);
    [exact ne| |exact cs0|exact ch0|exact cu|exact cv].
   unfold e,g,fst_cell,snd_cell;cbn [project map regs nth word];rewrite physical;reflexivity. }
 destruct h as [var code num|mode tag labels];[destruct var;apply unmark;discriminate|destruct mode;try (apply unmark;discriminate)]. clear unmark.
 pose (ct:=fst (snd ch));pose (t1:=fst_cell tag ct);pose (t2:=snd_cell tag ct).
 assert (bad:shape_of 1 tag<>app->derives G(link_packet p n (word d)(binary TLam A body)(value 3 (node_view ArithmeticBinaryConstructors.LamNode tag labels))u v)).
 { intro ne;eapply (inert_row _ _ _ _ _ _ _ _ (bad_tag (shape_of 1 tag)) [d;a;b;t1;t2;g;U;V] D);
    [exact ne| |exact cs0|exact ch0|exact cu|exact cv].
   unfold t1,t2,fst_cell,snd_cell;cbn [project map regs nth word];rewrite physical;reflexivity. }
 destruct tag as [var code num|mode l r];[destruct var;apply bad;discriminate|destruct mode;try (apply bad;discriminate)]. clear bad.
 pose (cl:=fst(snd ct));pose (cr:=snd(snd ct)).
 pose (l1:=fst_cell l cl);pose (l2:=snd_cell l cl);pose(r1:=fst_cell r cr);pose(r2:=snd_cell r cr).
 assert (badl:shape_of 0 l<>universe->derives G(link_packet p n (word d)(binary TLam A body)
   (binary TLam (binary TApp (value 1 l)(value 1 r)) (value 2 labels))u v)).
 { intro ne;eapply (inert_row _ _ _ _ _ _ _ _ (bad_left (shape_of 0 l)) [d;a;b;l1;l2;t2;g;U;V] D);
    [exact ne| |exact cs0|exact ch0|exact cu|exact cv].
   unfold l1,l2,fst_cell,snd_cell;cbn [project map regs nth word];rewrite physical;reflexivity. }
 destruct l as [var code i|mode x y];[destruct var;[apply badl;discriminate|]|destruct mode;apply badl;discriminate]. clear badl.
 assert (badr:shape_of 0 r<>universe->derives G(link_packet p n (word d)(binary TLam A body)
   (binary TLam (binary TApp (unary TSort code)(value 1 r)) (value 2 labels))u v)).
 { intro ne;eapply (inert_row _ _ _ _ _ _ _ _ (bad_right (shape_of 0 r)) [d;a;b;l1;r1;r2;g;U;V] D);
    [exact ne| |exact cs0|exact ch0|exact cu|exact cv].
   unfold r1,r2,fst_cell,snd_cell;cbn [project map regs nth word];rewrite physical;reflexivity. }
 destruct r as [var c j|mode x y];[destruct var;[apply badr;discriminate|]|destruct mode;apply badr;discriminate].
 exact (selected _ _ _ _ _ _ _ _ _ _ _ _ _ D (all_cells _ _ [d;a;b;l1;r1;g;U;V;l2;r2])
      (snd cl)(snd cr) cs0 ch0 cu cv).
Qed.
Lemma link_total G p n d s h u v (D:layer G p)(deg:derives G(Le d (p 4)))
 (CS:derives G(sc (p 4)(p 5)n s))(CH:derives G(sc (p 4)(p 5)n h))
 (CU:derives G(sc (p 4)(p 5)n u))(CV:derives G(sc (p 4)(p 5)n v)):
 derives G(link_packet p n d s h u v).
Proof.
 eapply (open_pair 1 3 _ _ _ _ _ _ _ (previous D) CS CH);intros J f m l r cl cr E F.
 rewrite link_packet_ren. pose (next:=move_layer _ _ _ _ m D).
 assert (su:derives J(sc (move f p 4)(move f p 5)(rn f n)(rn f u))) by (pose proof(m _ CU)as z;rewrite sc_ren in z;exact z).
 assert (sv:derives J(sc (move f p 4)(move f p 5)(rn f n)(rn f v))) by (pose proof(m _ CV)as z;rewrite sc_ren in z;exact z).
 pose (P:=classified J (move f p) (rn f n) (bounded_cell _ (m _ deg)) l r (rn f u)(rn f v) next cl cr su sv).
 assert (ret:forall s h s' h',derives J(Eq s s')->derives J(Eq h h')->
   derives J(link_packet (move f p)(rn f n)(rn f d)s h(rn f u)(rn f v))->
   derives J(link_packet (move f p)(rn f n)(rn f d)s' h'(rn f u)(rn f v))).
 { intros f0 m0 f1 m1 ef em z;unfold link_packet in *.
   eapply (open_packet _ _ _ _ _ _ _ _ _ z);intros K g more x y c row X Y C;rewrite packet_ren.
   eapply pack;[|exact X|exact Y|exact C].
   eapply (ArithmeticCallArguments.facts_equal _ _ _ _ (map (rn g) [rn f d;f0;m0;rn f u;rn f v]++[x;y;c]) _);[reflexivity| |exact row].
   intros [|[|[|[|[|[|[|[|i]]]]]]]] bnd;try apply eq_reflexivity;first [exact(more _ ef)|exact(more _ em)|cbn in bnd;lia]. }
 exact(ret _ _ _ _ E F P).
Qed.
