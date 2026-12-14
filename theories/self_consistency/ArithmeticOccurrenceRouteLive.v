(** A funded occurrence route remembers its literal source triple and admits
    any real subsequent operation. New scalar bounds come from the external
    operations themselves; all digits use a single fixed relation and radix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOccurrenceRoutes ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteBudget ArithmeticLiftedPassProgram ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceRouteLive.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOccurrenceRoutes.ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget.ArithmeticOccurrenceRouteBudget ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation active:=ArithmeticLiftedPassProgram.fact.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation copybox:=ArithmeticOccurrenceRouteSteps.copy_tables.
Definition triple z n t l:=And (Le n z)(And (Le t z)(Le l z)).
Definition funds (p:fs) z H:=And (tables p)(And (reserve p z H)(And (Le (p 3) z)(And (Le (p 5) z)(Le (p 7) z)))).
Definition live p z d word m t l n u a:=And (short z d word)(And (triple z m t l)(And (triple z n u a)(track p (width z)d word m t l n u a))).
Lemma width_ren z f:rn f (width z)=width (rn f z).
Proof. unfold width,code;cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma live_ren p z d w m t l n u a f:rename_formula f (live p z d w m t l n u a)=live (ren f p)(rn f z)(rn f d)(rn f w)(rn f m)(rn f t)(rn f l)(rn f n)(rn f u)(rn f a).
Proof. unfold live,short,triple;cbn [rename_formula rename_term];rewrite track_ren,width_ren;reflexivity. Qed.
Local Ltac get V:=first [exact V|exact (and_left _ _ _ V)|let W:=constr:(and_right _ _ _ V) in get W].
Local Ltac components V:=first [get V|get (and_left _ _ _ (and_right _ _ _ V))|get (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ V)))].
Definition start G p z H m t l (M:derives G (funds p z H))(F:derives G (triple z m t l)):derives G (live p z Zero Zero m t l m t l).
Proof.
 apply and_intro;[apply empty|apply and_intro;[exact F|apply and_intro;[exact F|]]].
 pose (s:=fun i=>nth i [width z;Zero;Zero;m;t;l] Zero).
 eapply (ArithmeticOccurrenceRouteSteps.start G p s);[get M| |].
 - intros i j;change (i<6) in j;destruct i as [|[|[|[|[|[|i]]]]]];try lia. all: eapply (local G p z H);[get M|];unfold s;cbn [nth];first [apply radix|apply zero|eapply small;get F].
 - eapply (head G p z H Zero Zero m t l m t l);[get M|apply zero|apply empty|intros [|[|[|[|[|[|i]]]]]];cbn [nth];first [get F|apply zero|destruct i;apply zero]].
Defined.
Definition sweep G p z H d w m t l n x s y a (M:derives G (funds p z H))(D:derives G (Le (Succ d) H))
 (O:derives G (live p z d w m t l n x s))(E:derives G (active (p 6)(p 7)n x s y a)):derives G (live p z (Succ d) w m t l n y a).
Proof.
 assert (V:forall i,derives G (Le (nth i [n;x;s;y;a] Zero) z)) by (intro i;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (p 6)(Succ(p 7)) Shift [n;x;s;y;a] i E)|get M]).
 assert (sw:derives G (short z (Succ d) w)) by (apply passed;get O).
 pose (r:=fun i=>nth i [width z;d;w;m;t;l;n;x;s;y;a] Zero).
 apply and_intro;[exact sw|apply and_intro;[get O|apply and_intro;[apply and_intro;[exact (V 0)|apply and_intro;[exact (V 3)|exact (V 4)]]|]]].
 eapply (ArithmeticOccurrenceRouteSteps.sweep G p r);[get M| | |get O|exact E].
 - intros i j;change (i<11) in j;destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];try lia. all: unfold r;cbn [nth];eapply (local G p z H);[get M|];first [apply radix|apply time;apply ArithmeticCallBounds.forget_successor;exact D|eapply word;[exact D|exact sw]|eapply small;first [components O|exact (V 3)|exact (V 4)]].
 - eapply (head G p z H (Succ d) w m t l n y a);[get M|exact D|exact sw|intros [|[|[|[|[|[|i]]]]]];cbn [nth];first [components O|exact (V 3)|exact (V 4)|apply zero|destruct i;apply zero]].
Defined.
Theorem copy G p z H d w m t l n x s k b c y a (M:derives G (funds p z H))(D:derives G (Le (Succ d) H))
 (O:derives G (live p z d w m t l (Succ n) x s))(E:derives G (moves (copybox p) k b c x s y a)):derives G (live p z (Succ d)(append (width z)d w k b c) m t l n y a).
Proof.
 assert (U:forall i,derives G (Le (nth i [k;b;x;y] Zero) z)) by (intro i;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (p 2)(Succ(p 3)) Substitute [k;b;x;y] i (and_left _ _ _ E))|get M]).
 assert (V:forall i,derives G (Le (nth i [c;k;x;s;a] Zero) z)) by (intro i;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (p 4)(Succ(p 5)) Context [c;k;x;s;a] i (and_right _ _ _ E))|get M]).
 assert (nn:derives G (Le n z)) by (apply ArithmeticCallBounds.forget_successor;components O).
 assert (sw:derives G (short z (Succ d)(append (width z)d w k b c))) by (eapply substituted;[get O|exact (U 0)|exact (U 1)|exact (V 0)]).
 pose (r:=fun i=>nth i [width z;d;w;m;t;l;n;x;s;y;a;k;b;c] Zero).
 apply and_intro;[exact sw|apply and_intro;[get O|apply and_intro;[apply and_intro;[exact nn|apply and_intro;[exact (U 3)|exact (V 4)]]|]]].
 eapply (ArithmeticOccurrenceRouteSteps.copy G p r);[get M| | |eapply and_right;eapply and_left;eapply and_right;exact M|get O|exact E|exact (digit _ _ _ _ _ (U 0)(U 1)(V 0))].
 - intros i j;change (i<14) in j;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]];try lia. all: unfold r;cbn [nth];eapply (local G p z H);[get M|];first [apply radix|apply time;apply ArithmeticCallBounds.forget_successor;exact D|eapply word;[apply ArithmeticCallBounds.forget_successor;exact D|get O]|eapply small;first [components O|exact nn|exact (U 3)|exact (V 4)|exact (U 0)|exact (U 1)|exact (V 0)]].
 - eapply (head G p z H (Succ d) (append (width z)d w k b c) m t l n y a);[get M|exact D|exact sw|intros [|[|[|[|[|[|i]]]]]];cbn [nth];first [components O|exact nn|exact (U 3)|exact (V 4)|apply zero|destruct i;apply zero]].
Qed.
End ArithmeticOccurrenceRouteLive.
Print Assumptions ArithmeticOccurrenceRouteLive.copy.
