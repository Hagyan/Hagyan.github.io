'use strict';
(() => {
  const toggle = document.getElementById('library-mode');
  const shelf = document.getElementById('home-bookshelf');
  const simple = document.getElementById('home-simple');
  if (!toggle || !shelf || !simple) return;
  let plain = false;
  const update = () => {
    shelf.hidden = plain;
    simple.hidden = !plain;
    toggle.setAttribute('aria-pressed', String(plain));
    toggle.textContent = plain ? 'Bookshelf view' : 'Simple view';
  };
  toggle.hidden = false;
  toggle.addEventListener('click', () => { plain = !plain; update(); });
  update();
})();
