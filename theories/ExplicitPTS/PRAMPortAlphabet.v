From Stdlib Require Import List.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetNativeRules NetHostTemplates
 NetPortVerifier PRAMVerifierBase PRAMFiniteAlphabet RAMPortGraph.
Import ListNotations.
Set Universe Polymorphism.
Definition word_controls:=[Wrap;Restore;Level;Second;Gather;Odd;Twin;Return].
Definition bit_controls:=[Boundary;Remaining;Grow;Extra;ReadExtra;Width;ReadWidth;DropN;DropR;Discard;More;Group;Marks;ReadGroup;DropMarks].
Lemma words_named w:In w word_controls. Proof. destruct w;cbn;tauto. Qed.
Lemma bits_named b:In b bit_controls. Proof. destruct b;cbn;tauto. Qed.
Definition front p q:=map(label_at p q)NetHostTemplates.labels++map NetPortVerifier.data NetNativeRules.heads++
 map Word word_controls++map Bits bit_controls.
Definition principals p q:=map Base(PRAMVerifierBase.names[p;q])++front p q.
Lemma signal_named p q x s:signal x=Some s->In x(front p q).
Proof. intro H;rewrite(known_signal p q x s H);apply in_or_app;left;apply in_map,NetHostTemplates.finite. Qed.
Lemma host_named p q s:In(Host s)(front p q).
Proof. apply in_or_app;left;change(In(label_at p q(NetHostTemplates.host s))(map(label_at p q)NetHostTemplates.labels));apply in_map,NetHostTemplates.finite. Qed.
Lemma data_named p q x h:head_at x=Some h->In x(front p q).
Proof. intro H;rewrite(known_data x h H);apply in_or_app;right;apply in_or_app;left;apply in_map,NetNativeRules.all_heads. Qed.
Lemma word_named p q w:In(Word w)(front p q).
Proof. apply in_or_app;right;apply in_or_app;right;apply in_or_app;left;apply in_map,words_named. Qed.
Lemma bit_named p q b:In(Bits b)(front p q).
Proof. apply in_or_app;right;apply in_or_app;right;apply in_or_app;right;apply in_map,bits_named. Qed.
Lemma cover p q c:(forall x y g,PRAMVerifierBase.table[p;q]x y=Some g->In x(PRAMVerifierBase.names[p;q])/\In y(PRAMVerifierBase.names[p;q]))->
 forall x y g,NetPortVerifier.table p q c x y=Some g->In x(principals p q)/\In y(principals p q).
Proof.
 intros Inner x y g;destruct y as [y|s|w|b|];[destruct x as [x| | | | ];try discriminate| | | |discriminate].
 - rewrite inherited;destruct(PRAMVerifierBase.table[p;q] x y)as [r|]eqn:R;try discriminate;intros _;
   destruct(Inner x y r R)as [X Y];split;apply in_or_app;left;now apply in_map.
 - cbn [NetPortVerifier.table];destruct(signal x)as [l|]eqn:H;try discriminate;intros _;split;apply in_or_app;right;
   [eapply signal_named;exact H|apply host_named].
 - cbn [NetPortVerifier.table];destruct(head_at x)as [h|]eqn:H;try discriminate;intros _;split;apply in_or_app;right;
   [eapply data_named;exact H|apply word_named].
 - cbn [NetPortVerifier.table];destruct(head_at x)as [h|]eqn:H;try discriminate;intros _;split;apply in_or_app;right;
   [eapply data_named;exact H|apply bit_named].
Qed.
Definition rule_book p q c:=PRAMFiniteAlphabet.book(NetPortVerifier.table p q c)(principals p q).
Definition alphabet p q c:=PRAMFiniteAlphabet.alphabet(NetPortVerifier.table p q c)(principals p q).
