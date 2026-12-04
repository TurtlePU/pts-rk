(** Supply the tagger's output registers after opening bounded packets for
    the particular source children read by each of its six clauses. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticTreeCodes ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainSyntax
 ArithmeticCallSyntax ArithmeticTypedSourceApplicationRules ArithmeticRelativeHornActions ArithmeticPositiveClosureSyntax.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage RuleStorage TagPackets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn := rename_term.
Local Abbreviation cap W H := (SubjectTags.model (ceiling W) H).
Local Abbreviation move f a := (fun i:nat=>rn f (a i)).

Lemma model_ren W H f : rename_formula f (cap W H)=cap (rn f W) (rn f H).
Proof. unfold SubjectTags.model,SubjectTags.table. rewrite ArithmeticPositiveClosureSyntax.least_rename,
 ArithmeticRelativeHornActions.operator_rename. cbn [rn]. now rewrite TagPackets.ceiling_ren. Qed.
Lemma node_ren k a f : rn f (node k a)=node k (move f a).
Proof. unfold node. rewrite !ArithmeticCallSyntax.pair_rename,!ArithmeticTypedSourceApplicationRules.codes_rename,!map_map.
 destruct k;reflexivity. Qed.

Lemma retarget G W H c t (eq:derives G(Eq c t))(p:derives G(packet W H c)):derives G(packet W H t).
Proof.
 pose proof(eq_subst G c t (packet (shift_term W)(shift_term H)(Var 0)))as cast.
 unfold inst in cast. rewrite !packet_sub,!instantiate_shift_term in cast. exact(cast eq p).
Qed.

Definition decorate k (a:nat->term) d m t u i :=
 let start:=1+fields k+kids k in
 if Nat.ltb i start then a i else nth (i-start) [d;m;t;u] Zero.
Lemma same_node k a d m t u : node k (decorate k a d m t u)=node k a.
Proof. destruct k;reflexivity. Qed.

Definition receipts G W H k (a:nat->term):Type:=match k with
 |sort_case|variable_case=>unit
 |product_case|application_case=>(derives G(packet W H (a 7))*derives G(packet W H (a 8)))%type
 |lambda_case=>(derives G(packet W H (a 8))*derives G(packet W H (a 10)))%type
 |conversion_case=>derives G(packet W H (a 7))
 end.

Lemma move_ready G W H c d m J f (act:extension G J f)(r:ready G W H c d m):
 ready J (rn f W)(rn f H)(rn f c)(rn f d)(rn f m).
Proof.
 destruct r as [row0 pd pm].
 pose proof(act _ (and_intro _ _ _ row0 (and_intro _ _ _ pd pm)))as z.
 change (derives J (rename_formula f (ready_formula W H c d m)))in z.
 rewrite formula_ren in z. apply state;[exact(and_left _ _ _ z)|exact(and_left _ _ _(and_right _ _ _ z))|exact(and_right _ _ _(and_right _ _ _ z))].
Qed.

Lemma two G W H x y Z (left:derives G(packet W H x))(right:derives G(packet W H y))
 (use:forall J f, extension G J f -> forall d m t u,
  ready J (rn f W)(rn f H)(rn f x)d m -> ready J (rn f W)(rn f H)(rn f y)t u -> derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(open_packet _ _ _ _ _ left). intros J f act d m one.
 pose proof(act _ right)as next. rewrite packet_ren in next.
 eapply(open_packet _ _ _ _ _ next). intros K g more t u second.
 pose proof(move_ready _ _ _ _ _ _ _ _ more one)as first.
 rewrite !rename_term_comp in first,second. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(use K (fun i=>g(f i)) _ (rn g d)(rn g m)t u first second).
 Unshelve. intros F h. pose proof(more _ (act _ h))as z. now rewrite ArithmeticDomainSyntax.rename_formula_comp in z.
Qed.

Lemma finish G W H k a d m t u (model0:derives G(cap W H))(price:derives G(Le(node k a)W))
 (prev:previous G W H k (decorate k a d m t u)):derives G(packet W H (node k a)).
Proof.
 rewrite <-(same_node k a d m t u).
 eapply intro_packet,seal;[exact model0|now rewrite same_node|exact prev].
Qed.

Theorem seal_packet G W H k a (model0:derives G(cap W H))(price:derives G(Le(node k a)W))
 (children:receipts G W H k a):derives G(packet W H (node k a)).
Proof.
 destruct k.
 1,2: eapply(finish _ _ _ _ _ Zero Zero Zero Zero model0 price);exact tt.
 1-3: destruct children as [left right];eapply(two _ _ _ _ _ _ left right);intros J f act d m t u one second.
 4: eapply(open_packet _ _ _ _ _ children);intros J f act d m one.
 all: rewrite packet_ren,node_ren;pose proof(act _ model0)as mm;rewrite model_ren in mm;
   pose proof(act _ price)as bound;cbn [rename_formula] in bound;rewrite node_ren in bound.
 1-3: eapply(finish _ _ _ _ _ d m t u mm bound);exact(one,second).
 eapply(finish _ _ _ _ _ d m Zero Zero mm bound);exact one.
Qed.
Print Assumptions seal_packet.
